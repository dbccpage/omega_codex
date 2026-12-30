import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Schreier.FreeGeneratorsDense

namespace AbsoluteGrothendieck.CurveGroupType.SchreierSpanningTrees
noncomputable section

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {X : Type} [MulAction F X] {U : Subgroup F} {b : X} {t : X → F}

def sc_k (hb : ∀ f : F, f • b = b ↔ f ∈ U) (ht : ∀ x : X, t x • b = x) (f : F) (x : X) : U :=
  ⟨(t x)⁻¹ * f * t (f⁻¹ • x), by
    rw [← hb, mul_smul, ht, mul_smul, smul_inv_smul, inv_smul_eq_iff, ht]⟩

theorem sc_k_mul (hb : ∀ f : F, f • b = b ↔ f ∈ U) (ht : ∀ x : X, t x • b = x) (f g : F) (x : X) :
    sc_k hb ht (f * g) x = sc_k hb ht f x * sc_k hb ht g (f⁻¹ • x) := by
  apply Subtype.ext
  simp [sc_k, mul_smul, mul_assoc]

theorem sc_k_inv (hb : ∀ f : F, f • b = b ↔ f ∈ U) (ht : ∀ x : X, t x • b = x) (f : F) (x : X) :
    sc_k hb ht f⁻¹ x = (sc_k hb ht f (f • x))⁻¹ := by
  apply Subtype.ext
  simp [sc_k, mul_assoc]

theorem sc_k_cont (hb : ∀ f : F, f • b = b ↔ f ∈ U) (ht : ∀ x : X, t x • b = x) (hU : IsOpen (U : Set F)) (x : X) :
    Continuous fun f : F => sc_k hb ht f x := by
  have h : Continuous fun f : F => t (f⁻¹ • x) :=
    (((sc_lc_pt U hU b hb (fun y : X => ⟨t y, ht y⟩) x).comp_continuous continuous_inv).comp t).continuous
  exact ((continuous_const.mul continuous_id).mul h).subtype_mk _

theorem sc_uniq [CompactSpace F] [Finite X] {ι : Type} [Fintype ι] {e : ι → F} (he : FreeOn Finset.univ e)
    (hb : ∀ f : F, f • b = b ↔ f ∈ U) (ht : ∀ x : X, t x • b = x) (h1 : t b = 1) (hU : IsOpen (U : Set F))
    {P : Type} [Group P] (φ ψ : U →* P) (hφ : IsLocallyConstant φ) (hψ : IsLocallyConstant ψ)
    (h : ∀ (i : ι) (x : X), φ (sc_k hb ht (e i) x) = ψ (sc_k hb ht (e i) x)) : φ = ψ := by
  let V : Subgroup F :=
    { carrier := {f : F | ∀ x : X, φ (sc_k hb ht f x) = ψ (sc_k hb ht f x)}
      one_mem' := fun x : X => by
        have h0 : sc_k hb ht 1 x = 1 := Subtype.ext (by simp [sc_k])
        rw [h0, map_one, map_one]
      mul_mem' := fun {f g : F} hf hg (x : X) => by
        rw [sc_k_mul, map_mul, map_mul, hf, hg]
      inv_mem' := fun {f : F} hf (x : X) => by
        rw [sc_k_inv, map_inv, map_inv, hf] }
  have hV : IsOpen (V : Set F) := by
    have h2 : (V : Set F) = ⋂ x : X, (fun f : F => (φ (sc_k hb ht f x), ψ (sc_k hb ht f x))) ⁻¹'
        {q : P × P | q.1 = q.2} := by
      ext f
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
      rfl
    rw [h2]
    exact isOpen_iInter_of_finite fun x : X =>
      ((hφ.comp_continuous (sc_k_cont hb ht hU x)).prodMk (hψ.comp_continuous (sc_k_cont hb ht hU x))) _
  ext u
  have h3 := sc_dense he V hV h u b
  have h4 : sc_k hb ht (u : F) b = u := by
    apply Subtype.ext
    have h5 : (u : F)⁻¹ • b = b := (hb _).2 (U.inv_mem u.2)
    simp [sc_k, h5, h1]
  rwa [h4] at h3

def sc_Tr (X P : Type) [Group P] : Equiv.Perm X →* MulAut (X → P) where
  toFun h :=
    { toFun := fun a q => a (h⁻¹ q)
      invFun := fun a q => a (h q)
      left_inv := fun a => by funext q; simp
      right_inv := fun a => by funext q; simp
      map_mul' := fun a b => rfl }
  map_one' := by ext a q; simp
  map_mul' h h' := by ext a q; simp

theorem exists_schreierCocycle_of_free [Finite X] {ι : Type} [Fintype ι] {e : ι → F} (he : FreeOn Finset.univ e)
    (hl : ∀ x : X, IsLocallyConstant fun f : F => f • x) {P : Type} [Group P] [Finite P] (a : ι → X → P) :
    ∃ c : F → X → P, IsLocallyConstant c ∧ (∀ (f g : F) (x : X), c (f * g) x = c f x * c g (f⁻¹ • x)) ∧
      ∀ i : ι, c (e i) = a i := by
  have : Finite (SemidirectProduct (X → P) (Equiv.Perm X) (sc_Tr X P)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨Φ, ⟨hΦ, hi⟩, -⟩ := he (SemidirectProduct (X → P) (Equiv.Perm X) (sc_Tr X P))
    fun i : ι => ⟨a i, MulAction.toPermHom F X (e i)⟩
  have hr : (SemidirectProduct.rightHom).comp Φ = MulAction.toPermHom F X :=
    sc_ext he _ _ (by rw [MonoidHom.coe_comp]; exact hΦ.comp _) (sc_lc_perm hl) fun i : ι => by
      rw [MonoidHom.comp_apply, hi i (Finset.mem_univ i)]; rfl
  refine ⟨fun f : F => (Φ f).left, hΦ.comp SemidirectProduct.left, fun f g x => ?_, fun i : ι => ?_⟩
  · have hy : (Φ f).right = MulAction.toPermHom F X f := DFunLike.congr_fun hr f
    simp only [map_mul, SemidirectProduct.mul_left, Pi.mul_apply]
    rw [hy]
    rfl
  · simp only [hi i (Finset.mem_univ i)]

end
end AbsoluteGrothendieck.CurveGroupType.SchreierSpanningTrees
