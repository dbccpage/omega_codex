import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Sum.Gamma
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Sum.UniqueComponent
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.ChainPoint
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Sum.Point
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.Square
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.FamilyDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.AlgebraUnits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem sum_fam (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (B : Bases O A) (hB : ∀ a n, B.root a n = RingHom.ker ((rootPt O s l h a n).hom O)) (a n : ℕ) :
    MC.HasSum A (B.pt a n) := by
  obtain ⟨𝔯, r_le, r_base, -, -, r_pt⟩ := B.of_root a n
  rw [hB a n] at r_le
  obtain ⟨𝔓, 𝔩, 𝔣, Φ, P_base, fst_pair₂, l_le, l_P, finProdFinEquiv_indexPair, f_P, f_Φ, hΦ, ev⟩ := sum_pt (O := O) s l h (tamePrimesSquareInput_of_frob_ne_zero s l h) a n
  have root_base := ((fam_root (O := O) (A := A) s l h).pt a n).base
  obtain ⟨S, ⟨lev, -⟩, ⟨fr, pc⟩, If, ⟨-, rp, ru⟩, ⟨-, Pp, Pu⟩, ⟨𝔯I, 𝔯p, -⟩, ⟨-, -, tu⟩⟩ :=
    (far_isLevel.and ((sum_free B a n).and (ev.and ((uniq_comp disc_ok root_base).and ((uniq_comp disc_ok P_base).and
      ((uniq_comp disc_ok r_base).and (uniq_comp isAssociativeExponents_zero (B.isBase a n)))))))).exists
  have le_sat : ∀ {J : Type} [Fintype J] {d : Exp J n} {𝔭 : Ideal (PlainUniversalRing O D J n)}, 𝔭.IsPrime →
      conditionSolutionIdeal O d D.F (.diag { modp := True }) S ≤ sat (conditionSolutionIdeal O d D.F (.diag { modp := True }) S) 𝔭 :=
    fun hp r hr => Ideal.subset_span ⟨1, fun h1 => hp.ne_top ((Ideal.eq_top_iff_one _).2 h1), by rwa [one_mul]⟩
  have sat_le : ∀ {𝔭 : Ideal (PlainUniversalRing O D Unit n)}, 𝔭.IsPrime → conditionSolutionIdeal O (disc n) D.F (.diag { modp := True }) S ≤ 𝔭 →
      sat (conditionSolutionIdeal O (disc n) D.F (.diag { modp := True }) S) 𝔭 ≤ 𝔭 := by
    intro 𝔭 hp hI
    rw [sat, Ideal.span_le]
    rintro r ⟨u, hu, hur⟩
    exact (hp.mem_or_mem (hI hur)).resolve_left hu
  have c1 := ru 𝔩 fst_pair₂ (le_inf_iff.1 If).1 l_le
  have c2 := Pu _ rp (le_sat root_base.prime) (c1.trans l_P)
  have c3 := ru _ 𝔯p (le_sat r_base.prime) ((sat_le r_base.prime 𝔯I).trans r_le)
  have c4 : sat (conditionSolutionIdeal O (disc n) D.F (.diag { modp := True }) S) 𝔓 ≤ 𝔯 := c2.trans (c3.trans (sat_le r_base.prime 𝔯I))
  have c5 : sat (conditionSolutionIdeal O (disc n) D.F (.diag { modp := True }) S) 𝔓 ≤ RingHom.ker Φ :=
    (Pu 𝔣 finProdFinEquiv_indexPair (le_inf_iff.1 If).2 f_P).trans f_Φ
  haveI := Pp
  have t1 : conditionSolutionIdeal O (0 : Exp Empty n) D.F (.diag { modp := True }) S ≤
      (sat (conditionSolutionIdeal O (disc n) D.F (.diag { modp := True }) S) 𝔓).comap (((uP O D Unit n).toChain (disc n)).hom O) :=
    (pall_diag_toChain S).trans (Ideal.comap_mono (le_sat P_base.prime))
  have t2 : (sat (conditionSolutionIdeal O (disc n) D.F (.diag { modp := True }) S) 𝔓).comap (((uP O D Unit n).toChain (disc n)).hom O) ≤
      B.pt a n := r_pt ▸ Ideal.comap_mono c4
  have t3 := tu _ inferInstance t1 t2
  obtain ⟨g1, g2, g3⟩ := sum_gamma s h ⟨S, lev⟩
  obtain ⟨cl, cs⟩ := chain_pt s hΦ
  exact ⟨⟨S, lev⟩, s.γ₁, Φ.comp (((uP O D Unit n).toChain (disc n)).hom O), fr, pc, g1, g2, g3, cl,
    t3.trans fun x hx => by rw [RingHom.mem_ker, AlgHom.comp_apply]; exact (RingHom.mem_ker).1 (c5 hx), cs⟩

end ArtinAllFieldsProofs.GrowthAtP
