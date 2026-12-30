import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.TwistedRing
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.FirstOrderGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroCorrection
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Pres ArtinAllFieldsProofs.BasePointObstruction IsLocalRing TrivSqZeroExt

variable {n : ℕ} {C : Type} [CommRing C] (N : Ideal C) (l : C)

def pr (a : C) (z : N) : sqz N := ⟨inl a + inr (z : C), show (inl a + inr (z : C) : DualNumber C).snd ∈ N by simp⟩

theorem squareZeroPair_fst (a : C) (z : N) : ((pr N a z : sqz N) : DualNumber C).fst = a := by simp [pr]
theorem squareZeroPair_snd (a : C) (z : N) : ((pr N a z : sqz N) : DualNumber C).snd = z := by simp [pr]

theorem sqz_ext_fst_snd {x y : sqz N} (h : (x : DualNumber C).fst = (y : DualNumber C).fst)
    (h' : (x : DualNumber C).snd = (y : DualNumber C).snd) : x = y := Subtype.ext (TrivSqZeroExt.ext h h')

def εT : N →+ TwistedSquareZeroRing N l := AddMonoidHom.mk' (fun z => Ideal.Quotient.mk _ (pr N 0 z)) fun z z' => by
  rw [← map_add]; exact congrArg _ (sqz_ext_fst_snd N (by simp [pr]) (by simp [pr]))

theorem ιT_eq (c : C) : ιT N l c = Ideal.Quotient.mk _ (pr N c 0) :=
  congrArg (Ideal.Quotient.mk _) (sqz_ext_fst_snd N (squareZeroPair_fst N c 0).symm (squareZeroPair_snd N c 0).symm)

theorem mk_squareZeroPair (a : C) (z : N) : Ideal.Quotient.mk (twist N l) (pr N a z) = ιT N l a + εT N l z := by
  rw [ιT_eq]; exact (congrArg _ (sqz_ext_fst_snd N (by simp [pr]) (by simp [pr]))).trans (map_add _ (pr N a 0) (pr N 0 z))

theorem ιT_mul_εT (c : C) (z : N) : ιT N l c * εT N l z = εT N l ⟨c * z, N.mul_mem_left c z.2⟩ := by
  rw [ιT_eq]; exact (map_mul _ _ _).symm.trans (congrArg _ (sqz_ext_fst_snd N (by simp [pr]) (by simp [pr, mul_comm])))

theorem εT_mul_εT (z z' : N) : εT N l z * εT N l z' = 0 := by
  show Ideal.Quotient.mk (twist N l) (pr N 0 z) * Ideal.Quotient.mk (twist N l) (pr N 0 z') = 0
  rw [← map_mul, show pr N 0 z * pr N 0 z' = 0 from sqz_ext_fst_snd N (by simp [pr]) (by simp [pr]), map_zero]

theorem ιT_of_mem (z : N) : ιT N l z = εT N l ⟨l * z, N.mul_mem_left l z.2⟩ := by
  rw [ιT_eq]; refine Ideal.Quotient.eq.2 (Ideal.subset_span ⟨z, z.2, ?_⟩)
  apply TrivSqZeroExt.ext <;> simp [pr]

theorem exists_rep (x : TwistedSquareZeroRing N l) : ∃ a z, x = ιT N l a + εT N l z := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨_, ⟨_, x.2⟩, (congrArg _ (sqz_ext_fst_snd N (y := pr N (x : DualNumber C).fst ⟨_, x.2⟩) (by simp [pr]) (by simp [pr]))).trans (mk_squareZeroPair N l _ _)⟩

def πT : TwistedSquareZeroRing N l →+* C ⧸ N :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk N).comp ((fstHom C C C).toRingHom.comp (sqz N).val.toRingHom))
    fun x hx => by
      refine (Ideal.span_le (I := RingHom.ker _)).2 ?_ hx
      rintro y ⟨m, hm, e⟩
      show Ideal.Quotient.mk N ((y : DualNumber C).fst) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, e]; simpa using hm

theorem πT_ιT (c : C) : πT N l (ιT N l c) = Ideal.Quotient.mk N c := by
  rw [ιT_eq]; show Ideal.Quotient.mk N ((pr N c 0 : sqz N) : DualNumber C).fst = _; rw [squareZeroPair_fst]
theorem πT_εT (z : N) : πT N l (εT N l z) = 0 := by
  show Ideal.Quotient.mk N ((pr N 0 z : sqz N) : DualNumber C).fst = 0; rw [squareZeroPair_fst, map_zero]

theorem εT_mem (z : N) : εT N l z ∈ twKer N l :=
  Ideal.mem_map_of_mem _ (show Ideal.Quotient.mk N ((pr N 0 z : sqz N) : DualNumber C).fst = 0 by rw [squareZeroPair_fst, map_zero])

theorem ιT_mem {a : C} (h : a ∈ N) : ιT N l a ∈ twKer N l := by rw [ιT_of_mem N l ⟨a, h⟩]; exact εT_mem N l _

theorem ιT_sub_mem {a b : C} (h : Ideal.Quotient.mk N a = Ideal.Quotient.mk N b) : ιT N l a - ιT N l b ∈ twKer N l := by
  rw [← map_sub]; exact ιT_mem N l (Ideal.Quotient.eq.1 h)

theorem twKer_eq {x : TwistedSquareZeroRing N l} (h : x ∈ twKer N l) : ∃ z : N, εT N l z = x := by
  obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h
  have hy : (y : DualNumber C).fst ∈ N := Ideal.Quotient.eq_zero_iff_mem.1 hy
  refine ⟨⟨l * (y : DualNumber C).fst, N.mul_mem_left l hy⟩ + ⟨(y : DualNumber C).snd, y.2⟩, ?_⟩
  rw [map_add, ← ιT_of_mem N l ⟨_, hy⟩, ← mk_squareZeroPair]
  exact congrArg _ (sqz_ext_fst_snd N (by simp [pr]) (by simp [pr]))

theorem twKer_mul {x y : TwistedSquareZeroRing N l} (hx : x ∈ twKer N l) (hy : y ∈ twKer N l) : x * y = 0 := by
  obtain ⟨z, rfl⟩ := twKer_eq N l hx
  obtain ⟨z', rfl⟩ := twKer_eq N l hy
  exact εT_mul_εT N l z z'

theorem ιT_mul_ker {a : C} (h : ∀ z ∈ N, a * z = 0) {x : TwistedSquareZeroRing N l} (hx : x ∈ twKer N l) : ιT N l a * x = 0 := by
  obtain ⟨z, rfl⟩ := twKer_eq N l hx
  rw [ιT_mul_εT, show (⟨a * z, N.mul_mem_left a z.2⟩ : N) = 0 from Subtype.ext (h z z.2), map_zero]

theorem isLocalRing [IsLocalRing C] (hN : N ≠ ⊤) : IsLocalRing (TwistedSquareZeroRing N l) ∧ IsLocalHom (ιT N l) := by
  have : Nontrivial (C ⧸ N) := Ideal.Quotient.nontrivial_iff.2 hN
  have : Nontrivial (TwistedSquareZeroRing N l) := (πT N l).domain_nontrivial
  have hu (a : C) (ha : IsUnit a) (z : N) : IsUnit (ιT N l a + εT N l z) :=
    IsNilpotent.isUnit_add_left_of_commute ⟨2, by rw [pow_two, εT_mul_εT]⟩ (ha.map _) (Commute.all _ _)
  refine ⟨IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_, ⟨fun a ha => ?_⟩⟩
  · obtain ⟨a, z, rfl⟩ := exists_rep N l x
    refine (IsLocalRing.isUnit_or_isUnit_one_sub_self a).imp (hu a · z) fun h => ?_
    have := hu _ h (-z)
    rwa [map_sub, map_one, map_neg, show 1 - ιT N l a + -εT N l z = 1 - (ιT N l a + εT N l z) by ring] at this
  · by_contra h
    have h' := ha.map (πT N l)
    rw [πT_ιT] at h'
    obtain ⟨b, hb⟩ := h'.exists_right_inv
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_one (Ideal.Quotient.mk N), Ideal.Quotient.eq] at hb
    refine (IsLocalRing.maximalIdeal.isMaximal C).ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have h1 := IsLocalRing.le_maximalIdeal hN hb
    have h2 := Ideal.mul_mem_right b (maximalIdeal C) ((IsLocalRing.mem_maximalIdeal a).2 h)
    simpa using Ideal.sub_mem _ h2 h1

def kε : el (n := n) N →+ El n (TwistedSquareZeroRing N l) :=
  AddMonoidHom.mk' (fun z => ⟨Matrix.of fun i k => εT N l ⟨(z : El n C).y i k, z.2.1 i k⟩, fun j => εT N l ⟨(z : El n C).e j, z.2.2 j⟩⟩)
    fun z z' => El.ext (Matrix.ext fun i k => map_add (εT N l) ⟨_, z.2.1 i k⟩ ⟨_, z'.2.1 i k⟩)
      (funext fun j => map_add (εT N l) ⟨_, z.2.2 j⟩ ⟨_, z'.2.2 j⟩)

theorem kε_mem (z : el (n := n) N) : kε N l z ∈ el (twKer N l) := ⟨fun _ _ => εT_mem N l _, fun _ => εT_mem N l _⟩

def pairClass (a b : El n C) (h : b - a ∈ el N) : El n (TwistedSquareZeroRing N l) := a.map (ιT N l) + kε N l ⟨b - a, h⟩

theorem pairClass_self (a : El n C) : pairClass N l a a (by simp) = a.map (ιT N l) := by
  have e : (⟨a - a, by simp⟩ : el (n := n) N) = 0 := Subtype.ext (sub_self a)
  rw [pairClass, e, map_zero, add_zero]

theorem gmul_sub_gmul_mem_el {t : Fin n → C} {a a' b b' : El n C} (h : b - a ∈ el N) (h' : b' - a' ∈ el N) :
    groupLaw₂ t b b' - groupLaw₂ t a a' ∈ el N := by
  rw [← Ideal.mk_ker (I := N), sub_ker] at h h' ⊢
  rw [map_groupMul, map_groupMul, h, h']

theorem gmul_pairClass (hN : N * N = ⊥) (t : Fin n → C) (a a' b b' : El n C) (h : b - a ∈ el N) (h' : b' - a' ∈ el N) :
    groupLaw₂ (ιT N l ∘ t) (pairClass N l a b h) (pairClass N l a' b' h') = pairClass N l (groupLaw₂ t a a') (groupLaw₂ t b b') (gmul_sub_gmul_mem_el N h h') := by
  let f : sqz N →+* C := (fstHom C C C).toRingHom.comp (sqz N).val.toRingHom
  let f' : sqz N →+* C :=
    { toFun := fun x => (x : DualNumber C).fst + (x : DualNumber C).snd
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun x y => by simp; ring
      map_mul' := fun x y => by
        have : (x : DualNumber C).snd * (y : DualNumber C).snd = 0 := by
          have := Ideal.mul_mem_mul x.2 y.2; rwa [hN, Ideal.mem_bot] at this
        simp; linear_combination -this }
  let T : Fin n → sqz N := fun j => pr N (t j) 0
  let G (a b : El n C) (h : b - a ∈ el N) : El n (sqz N) :=
    ⟨Matrix.of fun i k => pr N (a.y i k) ⟨(b - a).y i k, h.1 i k⟩, fun j => pr N (a.e j) ⟨(b - a).e j, h.2 j⟩⟩
  have eG (a b : El n C) (h : b - a ∈ el N) :
      (G a b h).map f = a ∧ (G a b h).map f' = b ∧ (G a b h).map (Ideal.Quotient.mk (twist N l)) = pairClass N l a b h :=
    ⟨El.ext (Matrix.ext fun i k => by simp [G, f, pr]) (funext fun j => by simp [G, f, pr]),
      El.ext (Matrix.ext fun i k => by simp [G, f', pr]) (funext fun j => by simp [G, f', pr]),
      El.ext (Matrix.ext fun i k => mk_squareZeroPair N l _ _) (funext fun j => mk_squareZeroPair N l _ _)⟩
  have eT : f ∘ T = t ∧ f' ∘ T = t ∧ Ideal.Quotient.mk (twist N l) ∘ T = ιT N l ∘ t :=
    ⟨funext fun j => by simp [T, f, pr], funext fun j => by simp [T, f', pr], funext fun j => (ιT_eq N l _).symm⟩
  have key : groupLaw₂ T (G a b h) (G a' b' h') = G (groupLaw₂ t a a') (groupLaw₂ t b b') (gmul_sub_gmul_mem_el N h h') := by
    have e0 : (groupLaw₂ T (G a b h) (G a' b' h')).map f = (G (groupLaw₂ t a a') (groupLaw₂ t b b') (gmul_sub_gmul_mem_el N h h')).map f := by
      rw [map_groupMul, (eG a b h).1, (eG a' b' h').1, (eG _ _ (gmul_sub_gmul_mem_el N h h')).1, eT.1]
    have e1 : (groupLaw₂ T (G a b h) (G a' b' h')).map f' = (G (groupLaw₂ t a a') (groupLaw₂ t b b') (gmul_sub_gmul_mem_el N h h')).map f' := by
      rw [map_groupMul, (eG a b h).2.1, (eG a' b' h').2.1, (eG _ _ (gmul_sub_gmul_mem_el N h h')).2.1, eT.2.1]
    have ext2 {x y : sqz N} (u : f x = f y) (u' : f' x = f' y) : x = y :=
      sqz_ext_fst_snd N u (by simp [f, f'] at u u'; linear_combination u' - u)
    exact El.ext (Matrix.ext fun i k => ext2 (congrFun₂ (congrArg El.y e0) i k) (congrFun₂ (congrArg El.y e1) i k))
      (funext fun j => ext2 (congrFun (congrArg El.e e0) j) (congrFun (congrArg El.e e1) j))
  have := congrArg (El.map (Ideal.Quotient.mk (twist N l))) key
  rwa [map_groupMul, (eG a b h).2.2, (eG a' b' h').2.2, (eG _ _ (gmul_sub_gmul_mem_el N h h')).2.2, eT.2.2] at this

theorem pairClass_congr {a a' b b' : El n C} {h : b - a ∈ el N} {h' : b' - a' ∈ el N} (ea : a = a') (eb : b = b') :
    pairClass N l a b h = pairClass N l a' b' h' := by subst ea eb; rfl

def E (z : el (n := n) N) : El n (TwistedSquareZeroRing N l) := 1 + kε N l z

theorem E_eq (z : el (n := n) N) : E N l z = pairClass N l (1 : El n C) ((1 : El n C) + (z : El n C)) (by simp) := by
  have e : (⟨(1 : El n C) + (z : El n C) - 1, by simp⟩ : el (n := n) N) = z := Subtype.ext (add_sub_cancel_left 1 _)
  rw [pairClass, e, El.map_one, E]

theorem gmul_kernelElement (hN : N * N = ⊥) (t : Fin n → C) (z z' : el (n := n) N) :
    groupLaw₂ (ιT N l ∘ t) (E N l z) (E N l z') = E N l (z + z') := by
  have hJ : ∀ a ∈ N, ∀ w ∈ N, a * w = 0 := fun a ha w hw => by
    have := Ideal.mul_mem_mul ha hw; rwa [hN, Ideal.mem_bot] at this
  have e1 : groupLaw₂ t (1 : El n C) 1 = 1 := groupMul_one t 1
  have e2 : groupLaw₂ t (1 + (z : El n C)) (1 + (z' : El n C)) = 1 + ((z + z' : el (n := n) N) : El n C) := by
    rw [groupMul_add_add hJ le_rfl (by simp) (by simp) z.2 z'.2, groupMul_one, AddSubgroup.coe_add, add_assoc]
  rw [E_eq, E_eq, gmul_pairClass N l hN, E_eq]
  exact pairClass_congr N l e1 e2

theorem E_zero : E N l (0 : el (n := n) N) = 1 := by simp [E]

theorem E_conj (hN : N * N = ⊥) (t : Fin n → C) (g : El n C) (z z' : el (n := n) N)
    (h : groupLaw₂ t (1 + (z : El n C)) g = groupLaw₂ t g (1 + (z' : El n C))) :
    groupLaw₂ (ιT N l ∘ t) (E N l z) (g.map (ιT N l)) = groupLaw₂ (ιT N l ∘ t) (g.map (ιT N l)) (E N l z') := by
  rw [E_eq, E_eq, ← pairClass_self N l g, gmul_pairClass N l hN, gmul_pairClass N l hN]
  exact pairClass_congr N l ((one_groupMul _ _).trans (groupMul_one _ _).symm) h

theorem map_one_add (z z' : el (n := n) N) (hy : ∀ i k, (z' : El n C).y i k = l * (z : El n C).y i k)
    (he : ∀ j, (z' : El n C).e j = l * (z : El n C).e j) : (1 + (z : El n C)).map (ιT N l) = E N l z' := by
  rw [matrixVectorPair_map_add, El.map_one, E]; congr 1
  exact El.ext (Matrix.ext fun i k => (ιT_of_mem N l ⟨_, z.2.1 i k⟩).trans (congrArg (εT N l) (Subtype.ext (hy i k).symm)))
    (funext fun j => (ιT_of_mem N l ⟨_, z.2.2 j⟩).trans (congrArg (εT N l) (Subtype.ext (he j).symm)))

theorem E_mod (z : el (n := n) N) : (E N l z).map (Ideal.Quotient.mk (twKer N l)) = 1 := by
  rw [E, ← res_iff]; simpa using kε_mem N l z

theorem mod_of_mod {g g' : El n C} (h : g.map (Ideal.Quotient.mk N) = g'.map (Ideal.Quotient.mk N)) :
    (g.map (ιT N l)).map (Ideal.Quotient.mk (twKer N l)) = (g'.map (ιT N l)).map (Ideal.Quotient.mk (twKer N l)) :=
  El.ext (Matrix.ext fun i k => Ideal.Quotient.eq.2 (ιT_sub_mem N l (congrFun₂ (congrArg El.y h) i k)))
    (funext fun j => Ideal.Quotient.eq.2 (ιT_sub_mem N l (congrFun (congrArg El.e h) j)))

end ArtinAllFieldsProofs.SquareZeroCorrection
