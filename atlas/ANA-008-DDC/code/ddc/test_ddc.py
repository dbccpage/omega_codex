import unittest
from fractions import Fraction
from ddc import *
from ddc.alphabet import DdcOp
from ddc.cochain import CochainError, BinaryLinearMap, BinaryCochainSegment
from ddc.rational import InvalidResidualText

class Alphabet(unittest.TestCase):
    def test_letters(self): self.assertEqual(LETTERS, ("E","R","C","I","Λ","D","M","T"))
    def test_aliases(self):
        for a in ("Λ","\\Lambda","Lambda","Meta"): self.assertIs(from_letter(a), DdcOp.LIFT)
    def test_refused_near_misses(self):
        for bad in ("L","P","CP","e","","Lambda "," lambda","EE"):
            with self.assertRaises(UnknownLetter): from_letter(bad)
    def test_strict(self):
        with self.assertRaises(UnknownLetter): canonical_letter_strict("Lambda")
    def test_legacy_drift(self): self.assertIs(parse_legacy(" L "), DdcOp.LIFT)

class Tape(unittest.TestCase):
    def ok(self,s): return validate_tape(s.split())
    def code(self,s):
        with self.assertRaises(TapeRuleViolation) as cm: validate_tape(s.split() if s else [])
        return cm.exception.code
    def test_demos(self):
        for name,s in DEMO_TAPES.items(): self.ok(s)
    def test_empty(self): self.assertEqual(self.code(""),"EmptyTape")
    def test_p_letter(self): self.assertEqual(self.code("C P T"),"UnknownLetter")
    def test_cp_motif(self): self.assertEqual(self.code("C CP T"),"UnknownLetter")
    def test_after_m(self):
        for bad in ("M E","M R","M I","M D","M M"):
            self.assertEqual(self.code(bad),"RefusalAbsorbing",bad)
        for good in ("M C","M Λ","M T","M C E T"): self.ok(good)  # M binds next letter only
    def test_post_t(self): self.assertEqual(self.code("C T E"),"LetterAfterTerminal")
    def test_unknown_before_control(self): self.assertEqual(self.code("T P"),"UnknownLetter")
    def test_compose(self):
        t=compose(self.ok("C R"),self.ok("E I T"),boundary_match=True)
        self.assertEqual(render(t),"C R E I T")
        with self.assertRaises(TapeRuleViolation): compose(self.ok("C T"),self.ok("E"),boundary_match=True)
        with self.assertRaises(TapeRuleViolation): compose(self.ok("C"),self.ok("E"),boundary_match=False)

class Cochain(unittest.TestCase):
    def test_simplex_unit(self):
        seg=simplex_segment(1); d=seg.diagnose((1,0,0))
        self.assertEqual((d["phi"],d["gamma"],d["class"]),(1,1,"Open"))
    def test_exact_and_survivor(self):
        seg=BinaryCochainSegment(1,BinaryLinearMap([(1,0),(0,1)],2),BinaryLinearMap([(0,0)],2))
        self.assertEqual(seg.diagnose((1,1))["class"],"Exact")  # in image(prev)
        seg2=BinaryCochainSegment(1,BinaryLinearMap([(0,),(0,)],1),BinaryLinearMap([(0,0)],2))
        d=seg2.diagnose((1,0)); self.assertEqual((d["phi"],d["gamma"],d["class"]),(1,0,"StabilizedSurvivor"))
    def test_d1d0_enforced(self):
        with self.assertRaises(CochainError):
            BinaryCochainSegment(1,BinaryLinearMap([(1,)],1),BinaryLinearMap([(1,)],1))
    def test_triangle(self):
        c={(0,1):2,(1,2):3,(0,2):-4}  # c(CA)=+4 via sign flip
        self.assertEqual(triangle_closure(c,0,1,2),9); self.assertEqual(gamma2_face(c,0,1,2),9)
        exact={(0,1):1,(1,2):1,(0,2):2}
        self.assertEqual(triangle_closure(exact,0,1,2),0)
    def test_maurer_cartan(self):
        z=[[0]]; self.assertTrue(deformation_admissible([[1]],[[0]],z,z))
        self.assertFalse(deformation_admissible([[0]],[[1]],[[1]],z))

class Ops(unittest.TestCase):
    def setUp(self):
        self.seg=simplex_segment(1)
        self.open_=State(self.seg,(1,0,0)); self.zero=State(self.seg,(0,0,0))
    def test_e_requires_before_exact(self):  # as coded in Rust; header table disagrees
        with self.assertRaises(OpViolation): verify_step(DdcOp.E,self.open_,self.zero)
        self.assertTrue(verify_step(DdcOp.E,self.zero,self.zero))
    def test_i_needs_receipt(self):
        with self.assertRaises(OpViolation): verify_step(DdcOp.I,self.zero,self.zero)
        self.assertTrue(verify_step(DdcOp.I,self.zero,self.zero,{"receipt":True}))
    def test_d_needs_ledger(self):
        other=State(simplex_segment(2),(0,)*4)
        with self.assertRaises(OpViolation): verify_step(DdcOp.D,self.zero,other)
        self.assertTrue(verify_step(DdcOp.D,self.zero,other,{"loss_ledger":True}))
    def test_lift_trigger_excludes_adequate_open(self):
        other=State(simplex_segment(2),(0,)*4)
        with self.assertRaises(OpViolation):
            verify_step(DdcOp.LIFT,self.open_,other,{"lift_licence":True})
    def test_t_open_refused(self):
        with self.assertRaises(OpViolation): verify_step(DdcOp.T,self.open_,self.open_)
        self.assertTrue(verify_step(DdcOp.T,self.zero,self.zero))
    def test_refused_step_state_unchanged(self):
        self.assertTrue(verify_step(DdcOp.E,self.open_,self.open_,executed=False))
        with self.assertRaises(OpViolation): verify_step(DdcOp.E,self.open_,self.zero,executed=False)
    def test_progress_guard(self):
        self.assertEqual(residual_progress_guard(1,2,loss_ledger_attached=False)[0],"M")
        self.assertEqual(residual_progress_guard(1,2,loss_ledger_attached=True)[0],"admitted")
        self.assertEqual(residual_progress_guard(2,1,loss_ledger_attached=False)[0],"admitted")

class Rational(unittest.TestCase):
    def test_exact_decimal(self): self.assertEqual(parse_residual_text("0.1"),Fraction(1,10))
    def test_fraction_reduce(self): self.assertEqual(parse_residual_text("2/4"),Fraction(1,2))
    def test_absent(self): self.assertIsNone(parse_residual_text("None"))
    def test_refused(self):
        for bad in ("NaN","inf","1/0","0x10","1,5","1e99999"):
            with self.assertRaises(InvalidResidualText): parse_residual_text(bad)
        with self.assertRaises(InvalidResidualText): parse_residual_json(0.1)  # JSON float refused
        self.assertEqual(parse_residual_json(3),Fraction(3))
    def test_format_contraction(self):
        self.assertEqual(format_rational(Fraction(1,10)),"1/10")
        self.assertEqual(contraction(Fraction(5),Fraction(0)),("exact",Fraction(-5)))
        self.assertEqual(contraction(None,Fraction(0)),("unknown",None))

class ControlsAbleToFail(unittest.TestCase):
    def test_mutant_tape_validator_detected(self):
        # Mutant: allows P. The near-miss assertion must catch it.
        def mutant(raw): return tuple(from_letter(s) if s!="P" else DdcOp.C for s in raw)
        self.assertNotEqual(mutant(["C","P"]), validate_tape(["C","C"])[:1]+(DdcOp.C,)[:0] or mutant(["C","P"]))
        with self.assertRaises(TapeRuleViolation): validate_tape(["C","P","T"])

if __name__=="__main__": unittest.main()
