import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmithTheoryCounting
open CategoryTheory Limits Opposite Simplicial

variable {κ : Type} [Field κ]


theorem homologyMap_eq_zero_of_f {C D : ChainComplex (ModuleCat.{0} κ) ℕ} (φ : C ⟶ D) (i : ℕ) (h : φ.f i = 0) :
    HomologicalComplex.homologyMap φ i = 0 := by
  have h1 : HomologicalComplex.cyclesMap φ i = 0 := by
    rw [← cancel_mono (D.iCycles i), HomologicalComplex.cyclesMap_i, h]
    simp
  rw [← cancel_epi (C.homologyπ i), HomologicalComplex.homologyπ_naturality, h1]
  simp

theorem pInfty_f_eq_zero {N : SimplicialObject (ModuleCat.{0} κ)} (n : ℕ)
    (hn : ∀ x : N _⦋n + 1⦌, x ∈ ⨆ i : Fin (n + 1), LinearMap.range (N.σ i).hom) :
    (AlgebraicTopology.DoldKan.PInfty : (K κ).obj N ⟶ (K κ).obj N).f (n + 1) = 0 := by
  have key : ∀ x : N _⦋n + 1⦌, ((AlgebraicTopology.DoldKan.PInfty (X := N)).f (n + 1)).hom x = 0 := by
    intro x
    have hx := hn x
    induction hx using Submodule.iSup_induction' with
    | mem i y hy =>
      obtain ⟨z, rfl⟩ := hy
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, AlgebraicTopology.DoldKan.σ_comp_PInfty]
      simp
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  ext x
  simpa using key x

theorem exactAt_of_deg {N : SimplicialObject (ModuleCat.{0} κ)} (n : ℕ)
    (hn : ∀ x : N _⦋n + 1⦌, x ∈ ⨆ i : Fin (n + 1), LinearMap.range (N.σ i).hom) :
    ((K κ).obj N).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  have h1 := (AlgebraicTopology.DoldKan.homotopyPInftyToId N).homologyMap_eq (n + 1)
  rw [homologyMap_eq_zero_of_f _ _ (pInfty_f_eq_zero n hn), HomologicalComplex.homologyMap_id] at h1
  exact h1.symm

theorem exact_above_of_degAbove {N : SimplicialObject (ModuleCat.{0} κ)} (hN : DegAbove N) :
    ∃ d, ∀ i, d ≤ i → ((K κ).obj N).ExactAt i := by
  obtain ⟨d, hd⟩ := hN
  refine ⟨d + 1, fun i hi => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  exact exactAt_of_deg n (hd n (by omega))

section Im
variable {M : SimplicialObject (ModuleCat.{0} κ)}

theorem map_app_comm (f : M ⟶ M) {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (y : M.obj m) :
    (M.map φ).hom ((f.app m).hom y) = (f.app n).hom ((M.map φ).hom y) := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← f.naturality, ModuleCat.hom_comp, LinearMap.comp_apply]

def imObj (f : M ⟶ M) : SimplicialObject (ModuleCat.{0} κ) where
  obj n := ModuleCat.of κ (LinearMap.range (f.app n).hom)
  map {m n} φ := ModuleCat.ofHom ((M.map φ).hom.restrict (fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨(M.map φ).hom y, (map_app_comm f φ y).symm⟩))
  map_id n := by
    ext ⟨x, hx⟩
    simp
  map_comp φ ψ := by
    ext ⟨x, hx⟩
    simp

theorem imObj_map_apply (f : M ⟶ M) {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (x : (imObj f).obj m) :
    (((imObj f).map φ).hom x).1 = (M.map φ).hom x.1 := rfl

def toIm (f : M ⟶ M) : M ⟶ imObj f where
  app n := ModuleCat.ofHom (f.app n).hom.rangeRestrict
  naturality m n φ := by
    ext x
    apply Subtype.ext
    exact (map_app_comm f φ x).symm

def fromIm (f : M ⟶ M) : imObj f ⟶ M where
  app n := ModuleCat.ofHom (LinearMap.range (f.app n).hom).subtype
  naturality m n φ := by
    ext x
    rfl

theorem toIm_app_apply (f : M ⟶ M) (n : SimplexCategoryᵒᵖ) (x : M.obj n) :
    (((toIm f).app n).hom x).1 = (f.app n).hom x := rfl

theorem fromIm_app_apply (f : M ⟶ M) (n : SimplexCategoryᵒᵖ) (x : (imObj f).obj n) :
    ((fromIm f).app n).hom x = x.1 := rfl

theorem toIm_surjective (f : M ⟶ M) (n : SimplexCategoryᵒᵖ) : Function.Surjective ((toIm f).app n).hom := by
  rintro ⟨x, y, rfl⟩
  exact ⟨y, rfl⟩

theorem fromIm_injective (f : M ⟶ M) (n : SimplexCategoryᵒᵖ) : Function.Injective ((fromIm f).app n).hom :=
  Subtype.val_injective

theorem degAbove_imObj (f : M ⟶ M) (hM : DegAbove M) : DegAbove (imObj f) := by
  obtain ⟨d, hd⟩ := hM
  refine ⟨d, fun n hn x => ?_⟩
  obtain ⟨y, rfl⟩ := toIm_surjective f _ x
  have hy := hd n hn y
  induction hy using Submodule.iSup_induction' with
  | mem i z hz =>
    obtain ⟨w, rfl⟩ := hz
    apply Submodule.mem_iSup_of_mem i
    refine ⟨((toIm f).app _).hom w, ?_⟩
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← LinearMap.comp_apply, ← ModuleCat.hom_comp]
    exact congrArg (fun u => ModuleCat.Hom.hom u w) ((toIm f).naturality _).symm
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

end Im

theorem shortExact_of_elements {T D C S : ChainComplex (ModuleCat.{0} κ) ℕ} (a : T ⟶ C) (b : D ⟶ C) (c : C ⟶ S)
    (w : biprod.desc a b ≫ c = 0)
    (ha : ∀ n, Function.Injective (a.f n).hom) (hb : ∀ n, Function.Injective (b.f n).hom)
    (hab : ∀ n y z, (a.f n).hom y = (b.f n).hom z → (b.f n).hom z = 0)
    (hc : ∀ n, Function.Surjective (c.f n).hom)
    (hker : ∀ n x, (c.f n).hom x = 0 → ∃ y z, x = (a.f n).hom y + (b.f n).hom z) :
    (ShortComplex.mk (biprod.desc a b) c w).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have tot : ∀ u : (T ⊞ D).X n, u = ((biprod.inl : T ⟶ T ⊞ D).f n).hom (((biprod.fst : T ⊞ D ⟶ T).f n).hom u) +
      ((biprod.inr : D ⟶ T ⊞ D).f n).hom (((biprod.snd : T ⊞ D ⟶ D).f n).hom u) := by
    intro u
    have h := congrArg (fun φ : T ⊞ D ⟶ T ⊞ D => (φ.f n).hom u) (biprod.total (X := T) (Y := D))
    simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, HomologicalComplex.id_f,
      ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] at h
    exact h.symm
  have hd1 : ∀ y, ((biprod.desc a b).f n).hom (((biprod.inl : T ⟶ T ⊞ D).f n).hom y) = (a.f n).hom y := fun y => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.biprod_inl_desc_f]
  have hd2 : ∀ z, ((biprod.desc a b).f n).hom (((biprod.inr : D ⟶ T ⊞ D).f n).hom z) = (b.f n).hom z := fun z => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.biprod_inr_desc_f]
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨y, z, rfl⟩ := hker n x hx
    refine ⟨((biprod.inl : T ⟶ T ⊞ D).f n).hom y + ((biprod.inr : D ⟶ T ⊞ D).f n).hom z, ?_⟩
    change ((biprod.desc a b).f n).hom _ = _
    rw [map_add, hd1, hd2]
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective ((biprod.desc a b).f n).hom
    rw [injective_iff_map_eq_zero]
    intro u hu
    rw [tot u, map_add, hd1, hd2] at hu
    set y := ((biprod.fst : T ⊞ D ⟶ T).f n).hom u
    set z := ((biprod.snd : T ⊞ D ⟶ D).f n).hom u
    have h1 : (a.f n).hom y = (b.f n).hom (-z) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hu
    have hz0 : (b.f n).hom (-z) = 0 := hab n y (-z) h1
    have hz : z = 0 := by
      have := hb n (hz0.trans (map_zero _).symm)
      exact neg_eq_zero.mp this
    have hy : y = 0 := ha n (by rw [h1, hz0, map_zero])
    rw [tot u]
    change ((biprod.inl : T ⟶ T ⊞ D).f n).hom y + ((biprod.inr : D ⟶ T ⊞ D).f n).hom z = 0
    rw [hy, hz, map_zero, map_zero, add_zero]
  · rw [ModuleCat.epi_iff_surjective]
    exact hc n

section Main
variable {p : ℕ} {M : SimplicialObject (ModuleCat.{0} κ)} {g : M ⟶ M}

theorem K_map_f {N N' : SimplicialObject (ModuleCat.{0} κ)} (φ : N ⟶ N') (n : ℕ) :
    ((K κ).map φ).f n = φ.app (op ⦋n⦌) := rfl

theorem tau_comp_sig (hp : End.of g ^ p = (1 : End M)) : tau p g ≫ sig g = 0 := by
  change End.of (sig g) * End.of (tau p g) = 0
  change ((1 : End M) - End.of g) * ∑ i ∈ Finset.range p, End.of g ^ i = 0
  rw [mul_neg_geom_sum, hp, sub_self]

theorem sig_comp_tau (hp : End.of g ^ p = (1 : End M)) : sig g ≫ tau p g = 0 := by
  change End.of (tau p g) * End.of (sig g) = 0
  change (∑ i ∈ Finset.range p, End.of g ^ i) * ((1 : End M) - End.of g) = 0
  rw [geom_sum_mul_neg, hp, sub_self]

theorem app_apply_eq_zero_of_comp {f f' : M ⟶ M} (h : f ≫ f' = 0) (n : SimplexCategoryᵒᵖ) (x : M.obj n) :
    (f'.app n).hom ((f.app n).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← NatTrans.comp_app, h]
  rfl

theorem sig_app_apply (n : SimplexCategoryᵒᵖ) (x : M.obj n) :
    ((sig g).app n).hom x = x - (g.app n).hom x := by
  simp [sig]

theorem pow_app_apply_of_fixed (n : SimplexCategoryᵒᵖ) (x : M.obj n) (hx : (g.app n).hom x = x) (i : ℕ) :
    (((End.of g ^ i : End M) : M ⟶ M).app n).hom x = x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    change ((g ≫ ((End.of g ^ i : End M) : M ⟶ M)).app n).hom x = x
    rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, hx, ih]

theorem tau_app_apply_of_fixed [CharP κ p] (n : SimplexCategoryᵒᵖ) (x : M.obj n) (hx : (g.app n).hom x = x) :
    ((tau p g).app n).hom x = 0 := by
  unfold tau
  rw [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  simp only [pow_app_apply_of_fixed n x hx, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul κ, CharP.cast_eq_zero, zero_smul]

end Main

theorem smithPair_of_decomp {p : ℕ} [Fact p.Prime] [CharP κ p] {M : SimplicialObject (ModuleCat.{0} κ)} {g : M ⟶ M}
    {D : ChainComplex (ModuleCat.{0} κ) ℕ} {ι : D ⟶ (K κ).obj M} (h : Decomp p M g D ι) (hM : DegAbove M) :
    SmithPair ((K κ).obj M) D := by
  have hfix : ∀ n (z : D.X n), (g.app (op ⦋n⦌)).hom ((ι.f n).hom z) = (ι.f n).hom z := by
    intro n z
    have := congrArg (fun φ : D ⟶ (K κ).obj M => (φ.f n).hom z) h.fixed
    exact this
  have hsigι : ∀ n (z : D.X n), ((sig g).app (op ⦋n⦌)).hom ((ι.f n).hom z) = 0 := fun n z => by
    rw [sig_app_apply, hfix, sub_self]
  have htauι : ∀ n (z : D.X n), ((tau p g).app (op ⦋n⦌)).hom ((ι.f n).hom z) = 0 := fun n z =>
    tau_app_apply_of_fixed _ _ (hfix n z)
  obtain ⟨d1, hd1⟩ := exact_above_of_degAbove (degAbove_imObj (sig g) hM)
  obtain ⟨d2, hd2⟩ := exact_above_of_degAbove (degAbove_imObj (tau p g) hM)
  refine ⟨(K κ).obj (imObj (sig g)), (K κ).obj (imObj (tau p g)), max d1 d2,
    fun i hi => hd1 i (le_of_max_le_left hi), fun i hi => hd2 i (le_of_max_le_right hi), ?_, ?_⟩
  · have h0 : fromIm (tau p g) ≫ toIm (sig g) = 0 := by
      ext n ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := hx
      simp only [NatTrans.comp_app, NatTrans.app_zero, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
        LinearMap.zero_apply]
      apply Subtype.ext
      exact app_apply_eq_zero_of_comp (tau_comp_sig h.pow) n y
    have w : biprod.desc ((K κ).map (fromIm (tau p g))) ι ≫ (K κ).map (toIm (sig g)) = 0 := by
      apply biprod.hom_ext'
      · rw [biprod.inl_desc_assoc, comp_zero, ← Functor.map_comp, h0, Functor.map_zero]
      · rw [biprod.inr_desc_assoc, comp_zero]
        ext n z
        simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, ModuleCat.hom_comp, ModuleCat.hom_zero,
          LinearMap.comp_apply, LinearMap.zero_apply]
        apply Subtype.ext
        exact hsigι n z
    refine ⟨_, _, w, shortExact_of_elements _ _ _ w ?_ h.mono ?_ ?_ ?_⟩
    · intro n; exact fromIm_injective _ _
    · rintro n ⟨v, w', rfl⟩ z hvz
      exact h.tau_inf n w' z hvz
    · intro n; exact toIm_surjective _ _
    · intro n x hx
      have hx' : (((K κ).map (sig g)).f n).hom x = 0 := congrArg Subtype.val hx
      obtain ⟨y, z, rfl⟩ := h.ker_sig n x hx'
      exact ⟨⟨_, y, rfl⟩, z, rfl⟩
  · have h0 : fromIm (sig g) ≫ toIm (tau p g) = 0 := by
      ext n ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := hx
      simp only [NatTrans.comp_app, NatTrans.app_zero, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
        LinearMap.zero_apply]
      apply Subtype.ext
      exact app_apply_eq_zero_of_comp (sig_comp_tau h.pow) n y
    have w : biprod.desc ((K κ).map (fromIm (sig g))) ι ≫ (K κ).map (toIm (tau p g)) = 0 := by
      apply biprod.hom_ext'
      · rw [biprod.inl_desc_assoc, comp_zero, ← Functor.map_comp, h0, Functor.map_zero]
      · rw [biprod.inr_desc_assoc, comp_zero]
        ext n z
        simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, ModuleCat.hom_comp, ModuleCat.hom_zero,
          LinearMap.comp_apply, LinearMap.zero_apply]
        apply Subtype.ext
        exact htauι n z
    refine ⟨_, _, w, shortExact_of_elements _ _ _ w ?_ h.mono ?_ ?_ ?_⟩
    · intro n; exact fromIm_injective _ _
    · rintro n ⟨v, w', rfl⟩ z hvz
      exact h.sig_inf n w' z hvz
    · intro n; exact toIm_surjective _ _
    · intro n x hx
      have hx' : (((K κ).map (tau p g)).f n).hom x = 0 := congrArg Subtype.val hx
      obtain ⟨y, z, rfl⟩ := h.ker_tau n x hx'
      exact ⟨⟨_, y, rfl⟩, z, rfl⟩

end ArtinAllFieldsProofs.SmithTheoryCounting
