import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.InvolutionIdeal
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.CoinducedModule
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.GroupRingModules
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.EulerCharacteristic
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ArtinImages
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ArithmeticModules
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
variable {Γ H X R M : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T] [AddCommGroup M]

variable (p r c T) in
def ιB : SpG p r →ₗ[IntegralGroupRing₂ Γ] BB p r c T := (FramingRelationSubmodule p r c T).mkQ ∘ₗ LinearMap.inl _ _ _
theorem presentationInclusion_globalCocycle (g : H) : ιB p r c T (dG p r g) = bd p r c T g := rfl
theorem presentationInclusion_inclusion (a : X) : ιB p r c T (inJ p _ _ a) = bX p r c T a := rfl

theorem mk_eq (s : SpG p r) (v : T ⊕ R → IntegralGroupRing₂ Γ) :
    (FramingRelationSubmodule p r c T).mkQ (s, v) = ιB p r c T s + ∑ t, v t • bb p r c T t := by
  rw [show (s, v) = (s, 0) + (0, v) by simp, map_add]
  congr 1
  rw [show ((0 : SpG p r), v) = ∑ t, v t • (0, Pi.single t 1) by
    ext1
    · simp [Prod.fst_sum]
    · rw [Prod.snd_sum]
      simp only [Prod.smul_snd, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single], map_sum]
  simp only [map_smul]; rfl

theorem comp_ιB {N : Type} [AddCommGroup N] [Module (IntegralGroupRing₂ Γ) N] (F : BB p r c T →ₗ[IntegralGroupRing₂ Γ] N)
    (h0 : ∀ a, F (bX p r c T a) = 0) (h1 : ∀ g, F (bd p r c T g) = 0) (s : SpG p r) :
    F (ιB p r c T s) = 0 := by
  have : F ∘ₗ ιB p r c T = 0 := Sp.ext (fun a => h0 a) (fun _ g => h1 g.1)
  exact LinearMap.congr_fun this s

variable (p r c T) in
def presentationAugmentation : BB p r c T →ₗ[IntegralGroupRing₂ Γ] IntegralGroupRing₂ Γ :=
  BB.lift 0 (fun g => o (p g) - 1) (Sum.elim 0 1)
    (fun g h => by simp only [map_mul, smul_eq_mul, mul_sub, mul_one]; abel)
    (fun n h => by simp [h]) (fun j => by simp)
theorem presentationAugmentation_moduleGen (a : X) : presentationAugmentation p r c T (bX p r c T a) = 0 := BB.lift_apply_moduleInclusion _ _ _ _ _ _ a
theorem presentationAugmentation_cocycleGen (g : H) : presentationAugmentation p r c T (bd p r c T g) = o (p g) - 1 := BB.lift_bd _ _ _ _ _ _ g
theorem presentationAugmentation_basis_inr (j : R) : presentationAugmentation p r c T (bb p r c T (Sum.inr j)) = 1 := BB.lift_apply_framingGenerator _ _ _ _ _ _ _
theorem presentationAugmentation_basis_inl (i : T) : presentationAugmentation p r c T (bb p r c T (Sum.inl i)) = 0 := BB.lift_apply_framingGenerator _ _ _ _ _ _ _

variable (p r c T) in
def qT (i : T) : BB p r c T →ₗ[IntegralGroupRing₂ Γ] IntegralGroupRing₂ Γ :=
  BB.lift 0 0 (fun s => if s = Sum.inl i then 1 else 0) (fun g h => by simp) (fun n h => by simp)
    (fun j => by simp)
theorem inlCoordinate_moduleGen (i : T) (a : X) : qT p r c T i (bX p r c T a) = 0 := BB.lift_apply_moduleInclusion _ _ _ _ _ _ a
theorem inlCoordinate_cocycleGen (i : T) (g : H) : qT p r c T i (bd p r c T g) = 0 := BB.lift_bd _ _ _ _ _ _ g
theorem inlCoordinate_basis (i : T) (s : T ⊕ R) : qT p r c T i (bb p r c T s) = if s = Sum.inl i then 1 else 0 :=
  BB.lift_apply_framingGenerator _ _ _ _ _ _ _

variable (p r c T) in
def qj (hc2 : ∀ j, c j * c j = 1) (j : R) : BB p r c T →ₗ[IntegralGroupRing₂ Γ] IntegralGroupRing₂ Γ :=
  BB.lift 0 0 (fun s => if s = Sum.inr j then 1 + o (p (c j)) else 0) (fun g h => by simp)
    (fun n h => by simp) (fun j' => by
      split_ifs with hj
      · cases hj
        rw [smul_eq_mul, sub_mul, mul_add, mul_one, one_mul, ← map_mul, ← map_mul p, hc2, map_one, map_one]
        simp only [LinearMap.zero_apply, Pi.zero_apply]
        abel
      · simp)
theorem inrCoordinate_moduleGen (hc2 : ∀ j, c j * c j = 1) (j : R) (a : X) : qj p r c T hc2 j (bX p r c T a) = 0 :=
  BB.lift_apply_moduleInclusion _ _ _ _ _ _ a
theorem inrCoordinate_cocycleGen (hc2 : ∀ j, c j * c j = 1) (j : R) (g : H) : qj p r c T hc2 j (bd p r c T g) = 0 :=
  BB.lift_bd _ _ _ _ _ _ g
theorem inrCoordinate_basis (hc2 : ∀ j, c j * c j = 1) (j : R) (s : T ⊕ R) :
    qj p r c T hc2 j (bb p r c T s) = if s = Sum.inr j then 1 + o (p (c j)) else 0 :=
  BB.lift_apply_framingGenerator _ _ _ _ _ _ _

theorem inlCoordinate_mkQ (i : T) (s : SpG p r) (v : T ⊕ R → IntegralGroupRing₂ Γ) :
    qT p r c T i ((FramingRelationSubmodule p r c T).mkQ (s, v)) = v (Sum.inl i) := by
  rw [mk_eq, map_add, comp_ιB _ (inlCoordinate_moduleGen i) (inlCoordinate_cocycleGen i), zero_add, map_sum]
  simp only [map_smul, inlCoordinate_basis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']; simp

theorem inrCoordinate_mkQ (hc2 : ∀ j, c j * c j = 1) (j : R) (s : SpG p r) (v : T ⊕ R → IntegralGroupRing₂ Γ) :
    qj p r c T hc2 j ((FramingRelationSubmodule p r c T).mkQ (s, v)) = v (Sum.inr j) * (1 + o (p (c j))) := by
  rw [mk_eq, map_add, comp_ιB _ (inrCoordinate_moduleGen hc2 j) (inrCoordinate_cocycleGen hc2 j), zero_add, map_sum]
  simp only [map_smul, inrCoordinate_basis, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']; simp

theorem inrCoordinate_mem_rightInvariantSubmodule (hc2 : ∀ j, c j * c j = 1) (j : R) (b : BB p r c T) :
    qj p r c T hc2 j b ∈ RightInvariantSubmodule (p (c j)) := by
  obtain ⟨⟨s, v⟩, rfl⟩ := (FramingRelationSubmodule p r c T).mkQ_surjective b
  rw [inrCoordinate_mkQ, mem_Ad, mul_assoc, add_mul, one_mul, ← map_mul, ← map_mul p, hc2, map_one, map_one,
    add_comm (o _)]

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
variable {Γ H X R M : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T] [AddCommGroup M]

theorem mem_range_of_coordinates_eq_zero (hc2 : ∀ j, c j * c j = 1) (hne : ∀ j, p (c j) ≠ 1) (b : BB p r c T)
    (hT : ∀ i, qT p r c T i b = 0) (hR : ∀ j, qj p r c T hc2 j b = 0) :
    b ∈ LinearMap.range (ιB p r c T) := by
  obtain ⟨⟨s, v⟩, rfl⟩ := (FramingRelationSubmodule p r c T).mkQ_surjective b
  rw [mk_eq]
  refine add_mem ⟨s, rfl⟩ (sum_mem fun t _ => ?_)
  rcases t with i | j
  · rw [← inlCoordinate_mkQ (c := c) i s v, hT i, zero_smul]; exact zero_mem _
  · have h0 : v (Sum.inr j) * (1 + o (p (c j))) = 0 := by rw [← inrCoordinate_mkQ hc2 j s v]; exact hR j
    have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
    rw [ker_eq hδ (hne j) h0]
    refine ⟨-(half (δ := p (c j)) (v (Sum.inr j)) • dG p r (c j)), ?_⟩
    rw [map_neg, map_smul, presentationInclusion_globalCocycle, bd_c, smul_smul, ← neg_smul]
    congr 1
    rw [mul_sub, mul_sub, mul_one, neg_sub]

theorem presentation_mem_addSubgroup_of_generators (V : AddSubgroup (BB p r c T)) (h0 : ∀ a, bX p r c T a ∈ V)
    (h1 : ∀ (γ : Γ) g, o γ • bd p r c T g ∈ V) (h2 : ∀ (γ : Γ) s, o γ • bb p r c T s ∈ V) (z) : z ∈ V := by
  let V' : Submodule (IntegralGroupRing₂ Γ) (BB p r c T) := mkSub (⨅ γ : Γ, V.comap (DistribSMul.toAddMonoidHom _ (o γ)))
    fun g a ha => AddSubgroup.mem_iInf.2 fun γ => by
      have := AddSubgroup.mem_iInf.1 ha (γ * g)
      change o γ • o g • a ∈ V
      rwa [o_smul_smul]
  have : z ∈ V' := BB.top V' (fun a => AddSubgroup.mem_iInf.2 fun γ => by
    change o γ • _ ∈ V
    rw [← map_smul]; exact h0 _) (fun g => AddSubgroup.mem_iInf.2 fun γ => h1 γ g)
    (fun s => AddSubgroup.mem_iInf.2 fun γ => h2 γ s) z
  have := AddSubgroup.mem_iInf.1 this 1
  change o (1 : Γ) • z ∈ V at this
  rwa [o_one_smul] at this

theorem presentation_addHom_ext {F G : BB p r c T →+ M} (h0 : ∀ a, F (bX p r c T a) = G (bX p r c T a))
    (h1 : ∀ (γ : Γ) g, F (o γ • bd p r c T g) = G (o γ • bd p r c T g))
    (h2 : ∀ (γ : Γ) s, F (o γ • bb p r c T s) = G (o γ • bb p r c T s)) (z) : F z = G z :=
  presentation_mem_addSubgroup_of_generators (F.eqLocus G) h0 h1 h2 z

theorem exists_presentation_addHom_lift (f : X →+ M) (x : Γ → H → M) (α : Γ → T ⊕ R → M)
    (hx : ∀ γ g h, x γ (g * h) = x γ g + x (γ * p g) h)
    (hn : ∀ γ n, p n = 1 → x γ n = f (o γ • r n))
    (hc : ∀ γ j, x γ (c j) = α (γ * p (c j)) (Sum.inr j) - α γ (Sum.inr j)) :
    ∃ F : BB p r c T →+ M, (∀ a, F (bX p r c T a) = f a) ∧ (∀ γ g, F (o γ • bd p r c T g) = x γ g) ∧
      ∀ γ s, F (o γ • bb p r c T s) = α γ s := by
  let X' : H → CoinducedFunctionModule₂ Γ M := fun g γ => x γ g
  let A' : T ⊕ R → CoinducedFunctionModule₂ Γ M := fun s γ => α γ s
  have h1 : ∀ g h, X' (g * h) = X' g + o (p g) • X' h := fun g h => funext fun γ => by
    rw [CoinducedFunctionModule₂.add, CoinducedFunctionModule₂.smul]; exact hx γ g h
  have h2 : ∀ n, p n = 1 → X' n = CoinducedFunctionModule₂.of (Γ := Γ) f (r n) := fun n hn' => funext fun γ => hn γ n hn'
  have h3 : ∀ j, X' (c j) = (o (p (c j)) - 1) • A' (Sum.inr j) := fun j => funext fun γ => by
    rw [sub_smul, one_smul]
    change x γ (c j) = (o (p (c j)) • A' (Sum.inr j)) γ - A' (Sum.inr j) γ
    rw [CoinducedFunctionModule₂.smul]; exact hc γ j
  refine ⟨CoinducedFunctionModule₂.ev.comp (BB.lift (CoinducedFunctionModule₂.of f) X' A' h1 h2 h3).toAddMonoidHom, fun a => ?_, fun γ g => ?_,
    fun γ s => ?_⟩
  · rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, BB.lift_apply_moduleInclusion]
    exact congrArg f (o_one_smul a)
  · rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul, BB.lift_bd]
    exact (CoinducedFunctionModule₂.smul γ (X' g) 1).trans (by rw [one_mul])
  · rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul, BB.lift_apply_framingGenerator]
    exact (CoinducedFunctionModule₂.smul γ (A' s) 1).trans (by rw [one_mul])

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]

def sec (hp : Function.Surjective p) (γ : Γ) : H := (hp γ).choose
theorem p_sec (hp : Function.Surjective p) (γ : Γ) : p (sec hp γ) = γ := (hp γ).choose_spec

def aug : SpG p r →ₗ[IntegralGroupRing₂ Γ] IntegralGroupRing₂ Γ :=
  Sp.lift 0 (fun _ g => o (p g) - 1)
    (fun _ g h => by simp only [Subgroup.coe_mul, map_mul, smul_eq_mul, mul_sub, mul_one]; abel)
    (fun _ n h => by simp [h])
theorem augmentation_inclusion (a : X) : aug (p := p) (r := r) (inJ p _ _ a) = 0 := Sp.lift_inJ _ _ _ _ a
theorem augmentation_globalCocycle (g : H) : aug (dG p r g) = o (p g) - 1 := by unfold dG; exact Sp.lift_universalCocycle _ _ _ _ _ _

def mu (hp : Function.Surjective p) : IntegralGroupRing₂ Γ →+ SpG p r :=
  AddMonoidHom.mk' (fun l => ∑ γ : Γ, l.coeff γ • dG p r (sec hp γ)) fun a b => by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
theorem mu_o (hp : Function.Surjective p) (γ : Γ) : mu (r := r) hp (o γ) = dG p r (sec hp γ) := by
  simp [mu, o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem smul_globalCocycle_eq_section (hp : Function.Surjective p) (γ : Γ) (g : H) :
    o γ • dG p r g = dG p r (sec hp (γ * p g)) - dG p r (sec hp γ) +
      inJ p _ _ (o (γ * p g) • r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)) := by
  have hn : p ((sec hp (γ * p g))⁻¹ * sec hp γ * g) = 1 := by simp [p_sec]
  have h1 := globalCocycle_mul (p := p) (r := r) (sec hp γ) g
  have h2 := globalCocycle_mul (p := p) (r := r) (sec hp (γ * p g)) ((sec hp (γ * p g))⁻¹ * sec hp γ * g)
  have h3 : dG p r ((sec hp (γ * p g))⁻¹ * sec hp γ * g) =
      inJ p _ _ (r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)) :=
    dd_eq_inJ_of_mem_ker (D := fun _ : Unit => ⊤) () ⟨_, trivial⟩ hn
  have e : sec hp (γ * p g) * ((sec hp (γ * p g))⁻¹ * sec hp γ * g) = sec hp γ * g := by group
  rw [e, p_sec] at h2
  rw [p_sec] at h1
  rw [map_smul, ← h3]
  rw [h1] at h2
  rw [← sub_eq_zero]; rw [← sub_eq_zero] at h2; rw [← h2]; abel

theorem sub_mu (hp : Function.Surjective p) (s : SpG p r) :
    s - mu hp (aug s) ∈ LinearMap.range (inJ p (fun _ : Unit => ⊤) fun _ => r) := by
  let V : AddSubgroup (SpG p r) := (LinearMap.range (inJ p (fun _ : Unit => ⊤) fun _ => r)).toAddSubgroup.comap
    (AddMonoidHom.id (SpG p r) - (mu hp).comp (aug (p := p) (r := r)).toAddMonoidHom)
  refine Sp.topA V (fun a => ?_) (fun γ i g => ?_) s
  · simp only [V, AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.mem_toAddSubgroup]
    rw [augmentation_inclusion, map_zero, sub_zero]; exact ⟨a, rfl⟩
  · simp only [V, AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.mem_toAddSubgroup]
    have : aug (o γ • dd p (fun _ : Unit => ⊤) (fun _ => r) i g) = o (γ * p g) - o γ := by
      rw [map_smul]; change o γ • aug (dG p r g) = _; rw [augmentation_globalCocycle, smul_eq_mul, mul_sub, mul_one, map_mul]
    rw [this, map_sub, mu_o, mu_o]
    change o γ • dG p r g - _ ∈ _
    rw [smul_globalCocycle_eq_section hp γ g]
    simp only [add_sub_cancel_left]
    exact ⟨_, rfl⟩

theorem presentationAugmentation_presentationInclusion (s : SpG p r) : presentationAugmentation p r c T (ιB p r c T s) = aug s := by
  have : presentationAugmentation p r c T ∘ₗ ιB p r c T = aug :=
    Sp.ext (fun a => by
      change presentationAugmentation p r c T (bX p r c T a) = aug (inJ p _ _ a)
      rw [presentationAugmentation_moduleGen, augmentation_inclusion]) (fun _ g => by
      change presentationAugmentation p r c T (bd p r c T g.1) = aug (dG p r g.1)
      rw [presentationAugmentation_cocycleGen, augmentation_globalCocycle])
  exact LinearMap.congr_fun this s

theorem exists_eq_moduleGen_of_augmentation_eq_zero (hp : Function.Surjective p) (s : SpG p r) (h : presentationAugmentation p r c T (ιB p r c T s) = 0) :
    ∃ a, ιB p r c T s = bX p r c T a := by
  rw [presentationAugmentation_presentationInclusion] at h
  obtain ⟨a, ha⟩ := sub_mu hp s
  rw [h, map_zero, sub_zero] at ha
  exact ⟨a, by rw [← ha]; rfl⟩

theorem norm_smul_cocycleGen_eq_transfer (S : Subgroup H) {g : H} (hg : g ∈ S) {x : X} (hv : IsTransferImage p r S g x) :
    GroupRingNormElement₂ (S.map p) • bd p r c T g = bX p r c T x := by
  obtain ⟨t, ht, rfl⟩ := hv
  have hpg : p g ∈ S.map p := ⟨g, hg, rfl⟩
  have key : ∀ π ∈ univ.filter (· ∈ S.map p), o π • bd p r c T g =
      bX p r c T (r (t π * g * (t (π * p g))⁻¹)) + bd p r c T (t (π * p g)) - bd p r c T (t π) := by
    intro π hπ
    have hπ' := (mem_filter.1 hπ).2
    have h2 := (ht π hπ').2
    have h4 := (ht (π * p g) (mul_mem hπ' hpg)).2
    have hn : p (t π * g * (t (π * p g))⁻¹) = 1 := by simp [h2, h4]
    have e1 := bd_mul (p := p) (r := r) (c := c) (T := T) (t π) g
    have e2 := bd_mul (p := p) (r := r) (c := c) (T := T) (t π * g * (t (π * p g))⁻¹) (t (π * p g))
    rw [show t π * g * (t (π * p g))⁻¹ * t (π * p g) = t π * g by group, bd_ker _ hn, hn,
      o_one_smul] at e2
    rw [h2] at e1
    calc o π • bd p r c T g = bd p r c T (t π * g) - bd p r c T (t π) := by rw [e1]; abel
      _ = _ := by rw [e2]
  rw [GroupRingNormElement₂, Finset.sum_smul, Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    map_sum]
  have reidx : ∑ π ∈ univ.filter (· ∈ S.map p), bd p r c T (t (π * p g)) =
      ∑ π ∈ univ.filter (· ∈ S.map p), bd p r c T (t π) := by
    refine Finset.sum_nbij' (· * p g) (· * (p g)⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro π hπ; exact mem_filter.2 ⟨mem_univ _, mul_mem (mem_filter.1 hπ).2 hpg⟩
    · intro π hπ; exact mem_filter.2 ⟨mem_univ _, mul_mem (mem_filter.1 hπ).2 (inv_mem hpg)⟩
    · intro π _; simp
    · intro π _; simp
    · intro π _; rfl
  rw [reidx, add_sub_cancel_right]

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
open Finset
variable {Γ H X : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  {p : H →* Γ} {r : H → X}

def uu (γ₀ γ : Γ) : Γ := if ord γ ≤ ord (γ₀ * γ) then γ else γ₀ * γ

section
variable {γ₀ : Γ} (hγ0 : γ₀ * γ₀ = 1)
theorem cosetRep_eq_or_eq_mul (γ : Γ) : uu γ₀ γ = γ ∨ uu γ₀ γ = γ₀ * γ := by
  unfold uu; split_ifs <;> simp
include hγ0
theorem involution_mul_mul_cancel (γ : Γ) : γ₀ * (γ₀ * γ) = γ := by rw [← mul_assoc, hγ0, one_mul]
theorem cosetRep_mul_left (γ : Γ) : uu γ₀ (γ₀ * γ) = uu γ₀ γ := by
  unfold uu
  rw [involution_mul_mul_cancel hγ0]
  by_cases h : ord γ = ord (γ₀ * γ)
  · have := ord_inj h
    rw [← this]
  · rcases lt_or_gt_of_ne h with h | h
    · rw [if_neg (not_le.2 h), if_pos h.le]
    · rw [if_pos h.le, if_neg (not_le.2 h)]
theorem eq_or_eq_mul_of_cosetRep_eq {a b : Γ} (h : uu γ₀ a = uu γ₀ b) : b = a ∨ b = γ₀ * a := by
  rcases cosetRep_eq_or_eq_mul a with ha | ha <;> rcases cosetRep_eq_or_eq_mul b with hb | hb <;> rw [ha, hb] at h
  · exact Or.inl h.symm
  · right; rw [h, involution_mul_mul_cancel hγ0]
  · right; exact h.symm
  · left; exact (mul_left_cancel h).symm
theorem exists_zpowers_mul_eq_cosetRep (γ : Γ) : ∃ ε ∈ Subgroup.zpowers γ₀, uu γ₀ γ = ε * γ := by
  rcases cosetRep_eq_or_eq_mul γ with h | h
  · exact ⟨1, one_mem _, by rw [h, one_mul]⟩
  · exact ⟨γ₀, Subgroup.mem_zpowers _, h⟩
end

section
variable (hp : Function.Surjective p) (γ₀ : Γ)
def tau (γ : Γ) : H := sec hp (uu γ₀ γ)
def kk (γ : Γ) (g : H) : H := tau hp γ₀ γ * g * (tau hp γ₀ (γ * p g))⁻¹

variable {hp γ₀}
theorem p_tau (γ : Γ) : p (tau hp γ₀ γ) = uu γ₀ γ := p_sec hp _
theorem transferCocycle_mem_comap_zpowers (hγ0 : γ₀ * γ₀ = 1) (γ : Γ) (g : H) : kk hp γ₀ γ g ∈ (Subgroup.zpowers γ₀).comap p := by
  obtain ⟨ε, hε, e⟩ := exists_zpowers_mul_eq_cosetRep hγ0 γ
  obtain ⟨ε', hε', e'⟩ := exists_zpowers_mul_eq_cosetRep hγ0 (γ * p g)
  rw [Subgroup.mem_comap, kk, map_mul, map_mul, map_inv, p_tau, p_tau, e, e']
  have : ε * γ * p g * (ε' * (γ * p g))⁻¹ = ε * ε'⁻¹ := by group
  rw [this]; exact mul_mem hε (inv_mem hε')
theorem transferCocycle_mul₂ (γ : Γ) (g h : H) : kk hp γ₀ γ (g * h) = kk hp γ₀ γ g * kk hp γ₀ (γ * p g) h := by
  unfold kk; rw [map_mul, mul_assoc γ]; group
theorem transferCocycle_mul_left (hγ0 : γ₀ * γ₀ = 1) (γ : Γ) (g : H) : kk hp γ₀ (γ₀ * γ) g = kk hp γ₀ γ g := by
  unfold kk tau; rw [cosetRep_mul_left hγ0, mul_assoc γ₀ γ (p g), cosetRep_mul_left hγ0]
theorem transferCocycle_of_mem_ker (γ : Γ) {n : H} (hn : p n = 1) : kk hp γ₀ γ n = tau hp γ₀ γ * n * (tau hp γ₀ γ)⁻¹ := by
  unfold kk; rw [hn, mul_one]
theorem transferCocycle_one (γ : Γ) : kk hp γ₀ γ 1 = 1 := by rw [transferCocycle_of_mem_ker γ (map_one p)]; group
end

section
variable (hr : Eqv p ⊤ r)
include hr
theorem r_mul {n n' : H} (h : p n = 1) (h' : p n' = 1) : r (n * n') = r n + r n' :=
  hr.1 n trivial n' trivial h h'
theorem r_one' : r 1 = 0 := by
  have := r_mul hr (map_one p) (map_one p); simpa using this
theorem r_inv' {n : H} (h : p n = 1) : r n⁻¹ = - r n := by
  have := r_mul hr h (by simp [h] : p n⁻¹ = 1)
  rw [mul_inv_cancel, r_one' hr] at this
  exact eq_neg_of_add_eq_zero_right this.symm
theorem r_conj (g : H) {n : H} (h : p n = 1) : r (g * n * g⁻¹) = o (p g) • r n := hr.2 g trivial n trivial h
end

section
variable (hp : Function.Surjective p) {γ₀ : Γ} (hγ0 : γ₀ * γ₀ = 1)
  (χ : (Subgroup.zpowers γ₀).comap p →* ℤˣ)
theorem ker_mem {n : H} (h : p n = 1) : n ∈ (Subgroup.zpowers γ₀).comap p := by
  rw [Subgroup.mem_comap, h]; exact one_mem _

def xx (γ : Γ) (g : H) : Additive ℤˣ := Additive.ofMul (χ ⟨kk hp γ₀ γ g, transferCocycle_mem_comap_zpowers hγ0 γ g⟩)

theorem characterCocycle_mul₂ (γ : Γ) (g h : H) : xx hp hγ0 χ γ (g * h) = xx hp hγ0 χ γ g + xx hp hγ0 χ (γ * p g) h := by
  unfold xx
  rw [← ofMul_mul, ← map_mul]
  congr 2
  exact Subtype.ext (transferCocycle_mul₂ γ g h)
theorem characterCocycle_mul_left (γ : Γ) (g : H) : xx hp hγ0 χ (γ₀ * γ) g = xx hp hγ0 χ γ g := by
  unfold xx
  congr 2
  exact Subtype.ext (transferCocycle_mul_left hγ0 γ g)
theorem characterCocycle_one₂ (γ : Γ) : xx hp hγ0 χ γ 1 = 0 := by
  unfold xx
  rw [show (⟨kk hp γ₀ γ 1, transferCocycle_mem_comap_zpowers hγ0 γ 1⟩ : (Subgroup.zpowers γ₀).comap p) = 1 from
    Subtype.ext (transferCocycle_one γ), map_one, ofMul_one]
theorem characterCocycle_of_mul_self_eq_one (γ : Γ) {g : H} (hg : g * g = 1) : xx hp hγ0 χ (γ * p g) g = - xx hp hγ0 χ γ g := by
  have := characterCocycle_mul₂ hp hγ0 χ γ g g
  rw [hg, characterCocycle_one₂] at this
  exact eq_neg_of_add_eq_zero_right this.symm

variable (hrs : ∀ x, ∃ n, p n = 1 ∧ r n = x)
def f0 (x : X) : Additive ℤˣ := Additive.ofMul (χ ⟨(hrs x).choose, ker_mem (hrs x).choose_spec.1⟩)

variable (hr : Eqv p ⊤ r) (hχ1 : ∀ n : (Subgroup.zpowers γ₀).comap p, p n.1 = 1 → r n.1 = 0 → χ n = 1)
include hr hχ1
theorem f0_ker {n : H} (hn : p n = 1) : f0 χ hrs (r n) = Additive.ofMul (χ ⟨n, ker_mem hn⟩) := by
  unfold f0
  congr 1
  have hm := (hrs (r n)).choose_spec
  set m := (hrs (r n)).choose
  have h1 : p (m * n⁻¹) = 1 := by simp [hm.1, hn]
  have h2 := hχ1 (⟨m, ker_mem hm.1⟩ * (⟨n, ker_mem hn⟩)⁻¹) h1 (by
    change r (m * n⁻¹) = 0
    rw [r_mul hr hm.1 (by simp [hn]), r_inv' hr hn, hm.2, add_neg_cancel])
  rw [map_mul, map_inv, mul_inv_eq_one] at h2
  exact h2
theorem f0_add (x y : X) : f0 χ hrs (x + y) = f0 χ hrs x + f0 χ hrs y := by
  obtain ⟨n, hn, rfl⟩ := hrs x
  obtain ⟨n', hn', rfl⟩ := hrs y
  rw [← r_mul hr hn hn', f0_ker χ hrs hr hχ1 (by simp [hn, hn']), f0_ker χ hrs hr hχ1 hn,
    f0_ker χ hrs hr hχ1 hn', ← ofMul_mul]
  congr 1
  exact map_mul χ ⟨n, ker_mem hn⟩ ⟨n', ker_mem hn'⟩
theorem inducedCharacterMap_smul_invariant {h₁ : H} (hh : p h₁ = γ₀) (x : X) : f0 χ hrs (o γ₀ • x) = f0 χ hrs x := by
  obtain ⟨n, hn, rfl⟩ := hrs x
  have hm : h₁ ∈ (Subgroup.zpowers γ₀).comap p := by rw [Subgroup.mem_comap, hh]; exact Subgroup.mem_zpowers _
  have e : o γ₀ • r n = r (h₁ * n * h₁⁻¹) := by rw [r_conj hr h₁ hn, hh]
  rw [e, f0_ker χ hrs hr hχ1 (by simp [hn]), f0_ker χ hrs hr hχ1 hn]
  congr 1
  rw [show (⟨h₁ * n * h₁⁻¹, _⟩ : (Subgroup.zpowers γ₀).comap p) = ⟨h₁, hm⟩ * ⟨n, ker_mem hn⟩ * (⟨h₁, hm⟩)⁻¹
    from rfl, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
theorem characterCocycle_of_mem_ker₂ {h₁ : H} (hh : p h₁ = γ₀) (γ : Γ) {n : H} (hn : p n = 1) :
    xx hp hγ0 χ γ n = f0 χ hrs (o γ • r n) := by
  have e : p (tau hp γ₀ γ * n * (tau hp γ₀ γ)⁻¹) = 1 := by simp [hn]
  unfold xx
  rw [show (⟨kk hp γ₀ γ n, transferCocycle_mem_comap_zpowers hγ0 γ n⟩ : (Subgroup.zpowers γ₀).comap p) =
    ⟨tau hp γ₀ γ * n * (tau hp γ₀ γ)⁻¹, ker_mem e⟩ from Subtype.ext (transferCocycle_of_mem_ker γ hn),
    ← f0_ker χ hrs hr hχ1 e, r_conj hr _ hn, p_tau]
  rcases cosetRep_eq_or_eq_mul γ (γ₀ := γ₀) with h | h
  · rw [h]
  · rw [h, ← o_smul_smul, inducedCharacterMap_smul_invariant χ hrs hr hχ1 hh]
end

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]

theorem lex_ord_asymm {a b u v : Γ} (h1 : ord u < ord v ∨ (u = v ∧ ord a < ord b))
    (h2 : ord v < ord u ∨ (v = u ∧ ord b < ord a)) : False := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · omega
  · rw [e2] at h1; omega
  · rw [e1] at h2; omega
  · omega

theorem lex_ord_total_of_ne {a b u v : Γ} (hab : a ≠ b) (h1 : ¬(ord u < ord v ∨ (u = v ∧ ord a < ord b)))
    (h2 : ¬(ord v < ord u ∨ (v = u ∧ ord b < ord a))) : False := by
  push Not at h1 h2
  have e : u = v := ord_inj (by omega)
  have h3 := h1.2 e
  have h4 := h2.2 e.symm
  exact hab (ord_inj (by omega))

def IsPreferredRepresentative (γ₀ δ γ : Γ) : Prop := ord (uu γ₀ γ) < ord (uu γ₀ (γ * δ)) ∨ (uu γ₀ γ = uu γ₀ (γ * δ) ∧ ord γ < ord (γ * δ))

section
variable (hp : Function.Surjective p) {γ₀ : Γ} (hγ0 : γ₀ * γ₀ = 1)
  (χ : (Subgroup.zpowers γ₀).comap p →* ℤˣ)

variable (c T) in
def al (γ : Γ) (s : T ⊕ R) : Additive ℤˣ :=
  Sum.elim (fun _ => 0) (fun j => if IsPreferredRepresentative γ₀ (p (c j)) γ then 0 else xx hp hγ0 χ (γ * p (c j)) (c j)) s

variable (hc2 : ∀ j, c j * c j = 1) (hne : ∀ j, p (c j) ≠ 1)
include hc2 hne
theorem characterCocycle_involution_eq_sub (γ : Γ) (j : R) :
    xx hp hγ0 χ γ (c j) = al c T hp hγ0 χ (γ * p (c j)) (Sum.inr j) - al c T hp hγ0 χ γ (Sum.inr j) := by
  have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
  have e : γ * p (c j) * p (c j) = γ := mul_d_d hδ γ
  have hcc := characterCocycle_of_mul_self_eq_one hp hγ0 χ γ (hc2 j)
  simp only [al, Sum.elim_inr]
  rw [e, hcc]
  by_cases h1 : IsPreferredRepresentative γ₀ (p (c j)) γ <;> by_cases h2 : IsPreferredRepresentative γ₀ (p (c j)) (γ * p (c j))
  · exfalso; unfold IsPreferredRepresentative at h1 h2; rw [e] at h2; exact lex_ord_asymm h1 h2
  · rw [if_pos h1, if_neg h2, sub_zero]
  · rw [if_neg h1, if_pos h2, zero_sub, neg_neg]
  · exfalso; unfold IsPreferredRepresentative at h1 h2; rw [e] at h2; exact lex_ord_total_of_ne (ne_d hδ (hne j) γ) h1 h2

theorem involutionPrimitive_mul_left (γ : Γ) (j : R) (hf : γ₀ * γ ≠ γ * p (c j)) :
    al c T hp hγ0 χ (γ₀ * γ) (Sum.inr j) = al c T hp hγ0 χ γ (Sum.inr j) := by
  have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
  simp only [al, Sum.elim_inr]
  have hR : IsPreferredRepresentative γ₀ (p (c j)) (γ₀ * γ) ↔ IsPreferredRepresentative γ₀ (p (c j)) γ := by
    unfold IsPreferredRepresentative
    rw [cosetRep_mul_left hγ0, mul_assoc γ₀ γ (p (c j)), cosetRep_mul_left hγ0]
    have hno : uu γ₀ γ ≠ uu γ₀ (γ * p (c j)) := fun h => by
      rcases eq_or_eq_mul_of_cosetRep_eq hγ0 h with e | e
      · exact ne_d hδ (hne j) γ e.symm
      · exact hf e.symm
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact absurd h hno
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact absurd h hno
  by_cases h : IsPreferredRepresentative γ₀ (p (c j)) γ
  · rw [if_pos (hR.2 h), if_pos h]
  · rw [if_neg (mt hR.1 h), if_neg h, mul_assoc, characterCocycle_mul_left]
end

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]

theorem even_of_units {n : ℤ} (h : n • Additive.ofMul (-1 : ℤˣ) = 0) : (2 : ℤ) ∣ n := by
  rw [← ofMul_zpow, ← ofMul_one] at h
  have h' := Additive.ofMul.injective h
  rcases Int.even_or_odd n with he | ho
  · exact even_iff_two_dvd.1 he
  · rw [ho.neg_one_zpow] at h'; exact absurd h' (by decide)

theorem two_dvd_inrCoordinate_coeff_of_invariant (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (hrs : ∀ x, ∃ n, p n = 1 ∧ r n = x)
    (hc2 : ∀ j, c j * c j = 1) (hne : ∀ j, p (c j) ≠ 1) (j₀ : R) (h₀ : H)
    (χ : (Subgroup.zpowers (p (h₀ * c j₀ * h₀⁻¹))).comap p →* ℤˣ)
    (hχ1 : ∀ n : (Subgroup.zpowers (p (h₀ * c j₀ * h₀⁻¹))).comap p, p n.1 = 1 → r n.1 = 0 → χ n = 1)
    (hχ2 : ∀ (x : (Subgroup.zpowers (p (h₀ * c j₀ * h₀⁻¹))).comap p) j h, x.1 = h * c j * h⁻¹ →
      (χ x = 1 ↔ ¬ (j = j₀ ∧ (p h = p h₀ ∨ p h = p (h₀ * c j₀)))))
    (b : BB p r c T) (hb : o (p (h₀ * c j₀ * h₀⁻¹)) • b = b) :
    (2 : ℤ) ∣ (qj p r c T hc2 j₀ b).coeff (p h₀) := by
  have hγ0 : p (h₀ * c j₀ * h₀⁻¹) * p (h₀ * c j₀ * h₀⁻¹) = 1 := by
    rw [← map_mul, show h₀ * c j₀ * h₀⁻¹ * (h₀ * c j₀ * h₀⁻¹) = h₀ * (c j₀ * c j₀) * h₀⁻¹ by group, hc2,
      mul_one, mul_inv_cancel, map_one]
  have hg0 : p (h₀ * c j₀ * h₀⁻¹) = p h₀ * p (c j₀) * (p h₀)⁻¹ := by rw [map_mul, map_mul, map_inv]
  obtain ⟨F, hF0, hF1, hF2⟩ := exists_presentation_addHom_lift (c := c) (T := T)
    (AddMonoidHom.mk' (f0 χ hrs) (f0_add χ hrs hr hχ1)) (xx hp hγ0 χ) (al c T hp hγ0 χ)
    (characterCocycle_mul₂ hp hγ0 χ) (fun γ n hn => characterCocycle_of_mem_ker₂ hp hγ0 χ hrs hr hχ1 (h₁ := h₀ * c j₀ * h₀⁻¹) rfl γ hn)
    (characterCocycle_involution_eq_sub hp hγ0 χ hc2 hne)
  let e : Additive ℤˣ := Additive.ofMul (-1)
  let Ψ1 : BB p r c T →+ Additive ℤˣ := F.comp (DistribSMul.toAddMonoidHom _ (o (p (h₀ * c j₀ * h₀⁻¹)))) - F
  let Ψ2 : BB p r c T →+ Additive ℤˣ := AddMonoidHom.mk' (fun z => (qj p r c T hc2 j₀ z).coeff (p h₀) • e)
    (fun a b => by rw [map_add, coeff_add', add_smul])
  have hΨ1 : ∀ z, Ψ1 z = F (o (p (h₀ * c j₀ * h₀⁻¹)) • z) - F z := fun z => rfl
  have hΨ2 : ∀ z, Ψ2 z = (qj p r c T hc2 j₀ z).coeff (p h₀) • e := fun z => rfl
  have hcond : ∀ γ j, (j = j₀ ∧ (uu (p (h₀ * c j₀ * h₀⁻¹)) γ = p h₀ ∨ uu (p (h₀ * c j₀ * h₀⁻¹)) γ = p h₀ * p (c j₀)))
      ∧ p (h₀ * c j₀ * h₀⁻¹) * γ = γ * p (c j) ↔
      (j = j₀ ∧ (γ = p h₀ ∨ γ * p (c j) = p h₀)) ∧ p (h₀ * c j₀ * h₀⁻¹) * γ = γ * p (c j) := by
    intro γ j
    by_cases hj : j = j₀
    · subst hj
      have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
      have a1 : ∀ x y : Γ, x = y * p (c j) ↔ x * p (c j) = y :=
        fun x y => ⟨fun h => by rw [h, mul_d_d hδ], fun h => by rw [← h, mul_d_d hδ]⟩
      simp only [true_and]
      constructor
      · rintro ⟨h, hf⟩
        refine ⟨?_, hf⟩
        rcases cosetRep_eq_or_eq_mul (γ₀ := p (h₀ * c j * h₀⁻¹)) γ with hu | hu <;> rw [hu] at h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ((a1 _ _).1 h)
        · rw [hf] at h
          rcases h with h | h
          · exact Or.inr h
          · exact Or.inl (mul_right_cancel h)
      · rintro ⟨h, hf⟩
        refine ⟨?_, hf⟩
        rcases cosetRep_eq_or_eq_mul (γ₀ := p (h₀ * c j * h₀⁻¹)) γ with hu | hu <;> rw [hu]
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ((a1 _ _).2 h)
        · rw [hf]
          rcases h with h | h
          · exact Or.inr (by rw [h])
          · exact Or.inl h
    · constructor
      · rintro ⟨⟨h, _⟩, _⟩; exact absurd h hj
      · rintro ⟨⟨h, _⟩, _⟩; exact absurd h hj
  have hR : ∀ γ j, al c T hp hγ0 χ (p (h₀ * c j₀ * h₀⁻¹) * γ) (Sum.inr j) - al c T hp hγ0 χ γ (Sum.inr j) =
      if (j = j₀ ∧ (γ = p h₀ ∨ γ * p (c j) = p h₀)) then e else 0 := by
    intro γ j
    by_cases hf : p (h₀ * c j₀ * h₀⁻¹) * γ = γ * p (c j)
    · rw [hf, ← characterCocycle_involution_eq_sub hp hγ0 χ hc2 hne γ j]
      have hk : kk hp (p (h₀ * c j₀ * h₀⁻¹)) γ (c j) = tau hp (p (h₀ * c j₀ * h₀⁻¹)) γ * c j * (tau hp (p (h₀ * c j₀ * h₀⁻¹)) γ)⁻¹ := by
        unfold kk; rw [← hf]; unfold tau; rw [cosetRep_mul_left hγ0]
      have hχ := hχ2 ⟨kk hp (p (h₀ * c j₀ * h₀⁻¹)) γ (c j), transferCocycle_mem_comap_zpowers hγ0 γ (c j)⟩ j _ hk
      rw [p_tau, map_mul p h₀ (c j₀)] at hχ
      have hc' := hcond γ j
      unfold xx
      by_cases hC : j = j₀ ∧ (γ = p h₀ ∨ γ * p (c j) = p h₀)
      · rw [if_pos hC]
        have h1 := (hc'.2 ⟨hC, hf⟩).1
        rcases Int.units_eq_one_or (χ ⟨kk hp (p (h₀ * c j₀ * h₀⁻¹)) γ (c j), transferCocycle_mem_comap_zpowers hγ0 γ (c j)⟩) with h | h
        · exact absurd h1 (hχ.1 h)
        · rw [h]
      · rw [if_neg hC]
        have h1 : ¬(j = j₀ ∧ (uu (p (h₀ * c j₀ * h₀⁻¹)) γ = p h₀ ∨ uu (p (h₀ * c j₀ * h₀⁻¹)) γ = p h₀ * p (c j₀))) := fun h => hC (hc'.1 ⟨h, hf⟩).1
        rw [hχ.2 h1, ofMul_one]
    · rw [involutionPrimitive_mul_left hp hγ0 χ hc2 hne γ j hf, sub_self, if_neg]
      rintro ⟨hj, h | h⟩ <;> apply hf <;> rw [hg0, hj]
      · rw [h]; group
      · rw [hj] at h; rw [← h]; group
  have key : ∀ z, Ψ1 z = Ψ2 z := by
    refine presentation_addHom_ext (fun a => ?_) (fun γ g => ?_) (fun γ s => ?_)
    · rw [hΨ1, hΨ2, ← map_smul, hF0, hF0, inrCoordinate_moduleGen, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_smul]
      simp only [AddMonoidHom.mk'_apply]
      rw [inducedCharacterMap_smul_invariant χ hrs hr hχ1 (h₁ := h₀ * c j₀ * h₀⁻¹) rfl, sub_self]
    · rw [hΨ1, hΨ2, o_smul_smul, hF1, hF1, characterCocycle_mul_left, sub_self, map_smul, inrCoordinate_cocycleGen, smul_zero,
        MonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_smul]
    · rw [hΨ1, hΨ2, o_smul_smul, hF2, hF2, map_smul, inrCoordinate_basis]
      rcases s with i | j
      · rw [if_neg (fun h => Sum.inl_ne_inr h), smul_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
          zero_smul]
        simp [al]
      · rw [hR γ j]
        symm
        by_cases hj : j = j₀
        · rw [if_pos (by rw [hj])]
          rw [← hj]
          have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
          have a1 : γ = p h₀ * p (c j) ↔ γ * p (c j) = p h₀ :=
            ⟨fun h => by rw [h, mul_d_d hδ], fun h => by rw [← h, mul_d_d hδ]⟩
          rw [smul_eq_mul, mul_add, mul_one, coeff_add', coeff_o, coeff_mul_o, coeff_o, inv_d hδ]
          by_cases h1 : γ = p h₀ <;> by_cases h2 : γ * p (c j) = p h₀
          · exfalso; apply hne j; rw [h1] at h2; simpa using h2
          · rw [if_pos h1, if_neg (mt a1.1 h2), if_pos ⟨rfl, Or.inl h1⟩, add_zero, one_smul]
          · rw [if_neg h1, if_pos (a1.2 h2), if_pos ⟨rfl, Or.inr h2⟩, zero_add, one_smul]
          · rw [if_neg h1, if_neg (mt a1.1 h2), if_neg (by rintro ⟨_, h | h⟩ <;> contradiction), add_zero,
              zero_smul]
        · rw [if_neg (fun h => hj (Sum.inr_injective h)), smul_zero, MonoidAlgebra.coeff_zero,
            Finsupp.zero_apply, zero_smul, if_neg (fun h => hj h.1)]
  have h0 := key b
  rw [hΨ1, hΨ2, hb, sub_self] at h0
  exact even_of_units h0.symm

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]

def eps : IntegralGroupRing₂ Γ →+ ℤ := AddMonoidHom.mk' (fun x => ∑ γ, x.coeff γ) (fun x y => by
  simp only [coeff_add', sum_add_distrib])
theorem eps_apply (x : IntegralGroupRing₂ Γ) : eps x = ∑ γ, x.coeff γ := rfl
theorem eps_o_mul (g : Γ) (x : IntegralGroupRing₂ Γ) : eps (o g * x) = eps x := by
  simp only [eps_apply, coeff_o_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun γ => x.coeff γ)
theorem eps_o (g : Γ) : eps (o g) = 1 := by
  simp only [eps_apply, coeff_o]; rw [sum_ite_eq]; simp
theorem augmentation_eq_zero_of_norm_smul (P : Subgroup Γ) {x : IntegralGroupRing₂ Γ} (h : eps (GroupRingNormElement₂ P • x) = 0) : eps x = 0 := by
  rw [GroupRingNormElement₂, Finset.sum_smul, map_sum] at h
  simp only [smul_eq_mul, eps_o_mul, sum_const, smul_eq_mul] at h
  rcases (by simpa using h : (∀ ⦃x : Γ⦄, x ∉ P) ∨ eps x = 0) with h' | h'
  · exact absurd (one_mem P) (@h' 1)
  · exact h'
theorem eps_aug (s : SpG p r) : eps (aug s) = 0 := by
  have := Sp.extA (f := eps.comp (aug (p := p) (r := r)).toAddMonoidHom) (g := 0)
    (fun a => by simp [augmentation_inclusion]) (fun γ i g => by
      change eps (aug (o γ • dG p r g.1)) = 0
      rw [map_smul, augmentation_globalCocycle, smul_eq_mul, mul_sub, mul_one, map_sub, ← map_mul, eps_o, eps_o, sub_self]) s
  simpa using this

theorem groupRing_eq_sum_coeff_smul₂ (x : IntegralGroupRing₂ Γ) : x = ∑ γ ∈ univ, x.coeff γ • o γ :=
  integralGroupRing_ext fun γ => by rw [coeff_sum_o, if_pos (mem_univ γ)]

theorem sp0 (hp : Function.Surjective p) (hinj : Function.Injective (bX p r c T)) (P : Subgroup Γ)
    (gloSP : ∀ x : X, (∀ g ∈ P, o g • x = x) → ∃ g ∈ P.comap p, IsTransferImage p r (P.comap p) g x)
    (s : SpG p r) (hz : ∀ g ∈ P, o g • ιB p r c T s = ιB p r c T s) : ∃ w, ιB p r c T s = GroupRingNormElement₂ P • w := by
  have hmap : (P.comap p).map p = P := Subgroup.map_comap_eq_self_of_surjective hp P
  obtain ⟨lam, hlam⟩ := (AbstractTraceModEll.nb_of_satisfiesHigman P TateCohomologyHigman.satisfiesHigman_groupRing).1 (presentationAugmentation p r c T (ιB p r c T s))
    (fun g hg => by rw [← map_smul, hz g hg])
  have he : eps lam = 0 := augmentation_eq_zero_of_norm_smul P (by rw [← hlam, presentationAugmentation_presentationInclusion, eps_aug])
  let s₀ : SpG p r := ∑ γ ∈ univ, lam.coeff γ • dG p r (sec hp γ)
  have haw : presentationAugmentation p r c T (ιB p r c T s₀) = lam := by
    rw [presentationAugmentation_presentationInclusion]
    simp only [s₀, map_sum, map_zsmul, augmentation_globalCocycle, p_sec]
    refine integralGroupRing_ext fun γ' => ?_
    rw [groupRing_coeff_finset_sum₂]
    simp only [coeff_zsmul, coeff_sub', coeff_o, coeff_one', mul_sub, mul_ite, mul_one, mul_zero,
      sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    have : ∑ x : Γ, lam.coeff x = 0 := he
    split_ifs
    · rw [this, sub_zero]
    · simp
  obtain ⟨a, ha⟩ := exists_eq_moduleGen_of_augmentation_eq_zero (c := c) (T := T) hp (s - GroupRingNormElement₂ P • s₀) (by
    rw [map_sub, map_smul, map_sub, map_smul, haw, ← hlam, sub_self])
  have hai : ∀ g ∈ P, o g • a = a := fun g hg => hinj (by
    rw [map_smul, ← ha, map_sub, map_smul, smul_sub, hz g hg, TateCohomologyHigman.of_smul_normElement_smul₂ hg])
  obtain ⟨g, hg, hv⟩ := gloSP a hai
  have h1 := norm_smul_cocycleGen_eq_transfer (c := c) (T := T) _ hg hv
  rw [hmap] at h1
  refine ⟨ιB p r c T s₀ + bd p r c T g, ?_⟩
  rw [smul_add, h1, ← ha, map_sub, map_smul]; abel

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]

theorem exists_norm_eq_of_invariant (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (hrs : ∀ x, ∃ n, p n = 1 ∧ r n = x)
    (hc2 : ∀ j, c j * c j = 1) (hne : ∀ j, p (c j) ≠ 1) (hinj : Function.Injective (bX p r c T))
    (P : Subgroup Γ)
    (gloSP : ∀ x : X, (∀ g ∈ P, o g • x = x) → ∃ g ∈ P.comap p, IsTransferImage p r (P.comap p) g x)
    (ind : ∀ (j₀ : R) (h₀ : H), ∃ χ : (Subgroup.zpowers (p (h₀ * c j₀ * h₀⁻¹))).comap p →* ℤˣ,
      (∀ n, p n.1 = 1 → r n.1 = 0 → χ n = 1) ∧ ∀ x j h, x.1 = h * c j * h⁻¹ →
        (χ x = 1 ↔ ¬ (j = j₀ ∧ (p h = p h₀ ∨ p h = p (h₀ * c j₀)))))
    (b : BB p r c T) (hb : ∀ g ∈ P, o g • b = b) : ∃ b', b = GroupRingNormElement₂ P • b' := by
  have nbL := AbstractTraceModEll.nb_of_satisfiesHigman (X := IntegralGroupRing₂ Γ) P TateCohomologyHigman.satisfiesHigman_groupRing
  have hu : ∀ i, ∃ u, qT p r c T i b = GroupRingNormElement₂ P • u := fun i =>
    nbL.1 _ (fun g hg => by rw [← map_smul, hb g hg])
  choose u hu using hu
  set b1 := b - GroupRingNormElement₂ P • ∑ i, u i • bb p r c T (Sum.inl i) with hyp366
  have hb1 : ∀ g ∈ P, o g • b1 = b1 := fun g hg => by rw [hyp366, smul_sub, hb g hg, TateCohomologyHigman.of_smul_normElement_smul₂ hg]
  have hT1 : ∀ i, qT p r c T i b1 = 0 := fun i => by
    rw [hyp366, map_sub, map_smul, map_sum]
    simp [inlCoordinate_basis, hu i]
  have hν : ∀ j, ∃ ν, qj p r c T hc2 j b1 = GroupRingNormElement₂ P • (ν * (1 + o (p (c j)))) := fun j => by
    have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
    refine R0 hδ (hne j) P (inrCoordinate_mem_rightInvariantSubmodule hc2 j b1) (fun g hg => by rw [← map_smul, hb1 g hg]) (fun γ hγ => ?_)
    obtain ⟨χ, h1, h2⟩ := ind j (sec hp γ)
    have hγ' : p (sec hp γ * c j * (sec hp γ)⁻¹) ∈ P := by
      rw [map_mul, map_mul, map_inv, p_sec]; exact hγ
    have := two_dvd_inrCoordinate_coeff_of_invariant hp hr hrs hc2 hne j (sec hp γ) χ h1 h2 b1 (hb1 _ hγ')
    rwa [p_sec] at this
  choose ν hν using hν
  set b2 := b1 - GroupRingNormElement₂ P • ∑ j, ν j • bb p r c T (Sum.inr j) with hyp367
  have hb2 : ∀ g ∈ P, o g • b2 = b2 := fun g hg => by rw [hyp367, smul_sub, hb1 g hg, TateCohomologyHigman.of_smul_normElement_smul₂ hg]
  have hT2 : ∀ i, qT p r c T i b2 = 0 := fun i => by
    rw [hyp367, map_sub, map_smul, map_sum, hT1]
    simp [inlCoordinate_basis]
  have hR2 : ∀ j, qj p r c T hc2 j b2 = 0 := fun j => by
    rw [hyp367, map_sub, map_smul, map_sum, hν j]
    simp [inrCoordinate_basis]
  obtain ⟨s, hs⟩ := mem_range_of_coordinates_eq_zero hc2 hne b2 hT2 hR2
  obtain ⟨w, hw⟩ := sp0 hp hinj P gloSP s (by rw [hs]; exact hb2)
  refine ⟨∑ i, u i • bb p r c T (Sum.inl i) + ∑ j, ν j • bb p r c T (Sum.inr j) + w, ?_⟩
  have e1 : b = b2 + GroupRingNormElement₂ P • ∑ j, ν j • bb p r c T (Sum.inr j) + GroupRingNormElement₂ P • ∑ i, u i • bb p r c T (Sum.inl i) := by
    rw [hyp367, hyp366]; abel
  rw [e1, ← hs, hw, smul_add, smul_add]; abel

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]

def AugmentationSubgroup₂ (P : Subgroup Γ) (M : Type) [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] : AddSubgroup M :=
  AddSubgroup.closure {x | ∃ g ∈ P, ∃ b : M, x = o g • b - b}

section
variable {M N : Type} [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] [AddCommGroup N] [Module (IntegralGroupRing₂ Γ) N]
  {P : Subgroup Γ}
theorem smul_sub_mem_augmentationSubgroup₂ {g : Γ} (hg : g ∈ P) (b : M) : o g • b - b ∈ AugmentationSubgroup₂ P M :=
  AddSubgroup.subset_closure ⟨g, hg, b, rfl⟩
theorem map_mem_augmentationSubgroup₂ (f : M →ₗ[IntegralGroupRing₂ Γ] N) {z : M} (hz : z ∈ AugmentationSubgroup₂ P M) : f z ∈ AugmentationSubgroup₂ P N := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, b, rfl⟩ := hx
    rw [map_sub, map_smul]; exact smul_sub_mem_augmentationSubgroup₂ hg _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
theorem norm_smul_eq_zero_of_mem_augmentationSubgroup {z : M} (hz : z ∈ AugmentationSubgroup₂ P M) : GroupRingNormElement₂ P • z = 0 := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, b, rfl⟩ := hx
    rw [smul_sub, TateCohomologyHigman.normElement_smul_of_smul₂ hg, sub_self]
  | zero => rw [smul_zero]
  | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
  | neg x _ hx => rw [smul_neg, hx, neg_zero]
end

theorem bd_one' : bd p r c T 1 = 0 := by
  have := bd_mul (p := p) (r := r) (c := c) (T := T) 1 1
  rw [mul_one, map_one, o_one_smul] at this
  simpa using this

theorem cocycleGen_mul_sub_mem_augmentationSubgroup {P : Subgroup Γ} {g : H} (hg : p g ∈ P) (h : H) :
    bd p r c T (g * h) - bd p r c T g - bd p r c T h ∈ AugmentationSubgroup₂ P (BB p r c T) := by
  rw [bd_mul, add_sub_cancel_left]; exact smul_sub_mem_augmentationSubgroup₂ hg _

variable (p r c T) in
def phi (P : Subgroup Γ) : P.comap p →* Multiplicative (BB p r c T ⧸ AugmentationSubgroup₂ P (BB p r c T)) where
  toFun x := Multiplicative.ofAdd (QuotientAddGroup.mk (bd p r c T x.1))
  map_one' := by simp [bd_one']
  map_mul' x y := by
    rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
    congr 1
    rw [QuotientAddGroup.eq]
    have := cocycleGen_mul_sub_mem_augmentationSubgroup (r := r) (c := c) (T := T) (P := P) x.2 y.1
    have e : -bd p r c T (x.1 * y.1) + (bd p r c T x.1 + bd p r c T y.1) =
      -(bd p r c T (x.1 * y.1) - bd p r c T x.1 - bd p r c T y.1) := by abel
    rw [Subgroup.coe_mul, e]; exact neg_mem this

theorem phi_eq_one {P : Subgroup Γ} {x : P.comap p} (h : phi p r c T P x = 1) : bd p r c T x.1 ∈ AugmentationSubgroup₂ P (BB p r c T) := by
  have : (QuotientAddGroup.mk (bd p r c T x.1) : BB p r c T ⧸ AugmentationSubgroup₂ P (BB p r c T)) = 0 := h
  exact (QuotientAddGroup.eq_zero_iff _).1 this

theorem cocycleGen_conj_mem_augmentationSubgroup {P : Subgroup Γ} (j : R) (h : H) (hx : p (h * c j * h⁻¹) ∈ P) :
    bd p r c T (h * c j * h⁻¹) ∈ AugmentationSubgroup₂ P (BB p r c T) := by
  have e3 := bd_mul (p := p) (r := r) (c := c) (T := T) h h⁻¹
  rw [mul_inv_cancel, bd_one'] at e3
  have e4 : o (p (h * c j)) • bd p r c T h⁻¹ = -(o (p (h * c j * h⁻¹)) • bd p r c T h) := by
    have : o (p (h * c j)) • bd p r c T h⁻¹ = o (p (h * c j * h⁻¹)) • o (p h) • bd p r c T h⁻¹ := by
      rw [o_smul_smul, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
    rw [this, ← smul_neg]
    congr 1
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e3.symm
  have e5 : o (p h) • bd p r c T (c j) = o (p (h * c j * h⁻¹)) • (o (p h) • bb p r c T (Sum.inr j)) -
      o (p h) • bb p r c T (Sum.inr j) := by
    rw [bd_c, sub_smul, one_smul, smul_sub, o_smul_smul, o_smul_smul, ← map_mul p, ← map_mul p,
      show h * c j * h⁻¹ * h = h * c j by group]
  rw [bd_mul, bd_mul, e4, e5]
  have : bd p r c T h + (o (p (h * c j * h⁻¹)) • (o (p h) • bb p r c T (Sum.inr j)) -
      o (p h) • bb p r c T (Sum.inr j)) + -(o (p (h * c j * h⁻¹)) • bd p r c T h) =
      (o (p (h * c j * h⁻¹)) • (o (p h) • bb p r c T (Sum.inr j)) - o (p h) • bb p r c T (Sum.inr j)) -
      (o (p (h * c j * h⁻¹)) • bd p r c T h - bd p r c T h) := by abel
  rw [this]
  exact sub_mem (smul_sub_mem_augmentationSubgroup₂ hx _) (smul_sub_mem_augmentationSubgroup₂ hx _)

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]

theorem sum_reidx {M : Type} [AddCommMonoid M] (P : Subgroup Γ) {q : Γ} (hq : q ∈ P) (f : Γ → M) :
    ∑ π ∈ univ.filter (· ∈ P), f (π * q) = ∑ π ∈ univ.filter (· ∈ P), f π := by
  refine Finset.sum_nbij' (· * q) (· * q⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro π hπ; exact mem_filter.2 ⟨mem_univ _, mul_mem (mem_filter.1 hπ).2 hq⟩
  · intro π hπ; exact mem_filter.2 ⟨mem_univ _, mul_mem (mem_filter.1 hπ).2 (inv_mem hq)⟩
  · intro π _; simp
  · intro π _; simp
  · intro π _; rfl

theorem cocycleGen_mem_augmentationSubgroup_of_mem_closure (P : Subgroup Γ) (w : H)
    (hw : w ∈ Subgroup.closure (CommutatorSet₃ (P.comap p) ∪ {n | p n = 1 ∧ r n = 0} ∪
      {x | x ∈ P.comap p ∧ ∃ j h, x = h * c j * h⁻¹})) : bd p r c T w ∈ AugmentationSubgroup₂ P (BB p r c T) := by
  have key : ∃ hw' : w ∈ P.comap p, phi p r c T P ⟨w, hw'⟩ = 1 := by
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with (hx | hx) | hx
      · obtain ⟨a, ha, b, hb, rfl⟩ := hx
        refine ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb), ?_⟩
        have : (⟨a * b * a⁻¹ * b⁻¹, mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)⟩ :
            P.comap p) = ⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩)⁻¹ * (⟨b, hb⟩)⁻¹ := rfl
        rw [this, map_mul, map_mul, map_mul, map_inv, map_inv,
          mul_right_comm (phi p r c T P ⟨a, ha⟩), mul_inv_cancel, one_mul, mul_inv_cancel]
      · obtain ⟨h1, h2⟩ := hx
        refine ⟨by rw [Subgroup.mem_comap, h1]; exact one_mem _, ?_⟩
        change Multiplicative.ofAdd (QuotientAddGroup.mk (bd p r c T x)) = 1
        rw [bd_ker _ h1, h2, map_zero]; rfl
      · obtain ⟨hxS, j, h, rfl⟩ := hx
        refine ⟨hxS, ?_⟩
        change Multiplicative.ofAdd (QuotientAddGroup.mk (bd p r c T (h * c j * h⁻¹))) = 1
        rw [(QuotientAddGroup.eq_zero_iff _).2 (cocycleGen_conj_mem_augmentationSubgroup j h hxS)]; rfl
    | one => exact ⟨one_mem _, map_one _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨hx', hx1⟩ := hx
      obtain ⟨hy', hy1⟩ := hy
      exact ⟨mul_mem hx' hy', by
        rw [show (⟨x * y, mul_mem hx' hy'⟩ : P.comap p) = ⟨x, hx'⟩ * ⟨y, hy'⟩ from rfl, map_mul, hx1, hy1,
          one_mul]⟩
    | inv x _ hx =>
      obtain ⟨hx', hx1⟩ := hx
      exact ⟨inv_mem hx', by
        rw [show (⟨x⁻¹, inv_mem hx'⟩ : P.comap p) = (⟨x, hx'⟩)⁻¹ from rfl, map_inv, hx1, inv_one]⟩
  obtain ⟨hw', h1⟩ := key
  exact phi_eq_one h1

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]

variable (p r c T) in
def CocycleCongruenceSubgroup₂ (P : Subgroup Γ) : AddSubgroup (BB p r c T) where
  carrier := {z | z ∈ LinearMap.range (ιB p r c T) ∧ ∃ g ∈ P.comap p, z - bd p r c T g ∈ AugmentationSubgroup₂ P (BB p r c T)}
  add_mem' := by
    rintro z z' ⟨hz, g, hg, hzg⟩ ⟨hz', g', hg', hzg'⟩
    refine ⟨add_mem hz hz', g * g', mul_mem hg hg', ?_⟩
    have e : z + z' - bd p r c T (g * g') = (z - bd p r c T g) + (z' - bd p r c T g') -
      (bd p r c T (g * g') - bd p r c T g - bd p r c T g') := by abel
    rw [e]; exact sub_mem (add_mem hzg hzg') (cocycleGen_mul_sub_mem_augmentationSubgroup hg g')
  zero_mem' := ⟨zero_mem _, 1, one_mem _, by rw [bd_one', sub_zero]; exact zero_mem _⟩
  neg_mem' := by
    rintro z ⟨hz, g, hg, hzg⟩
    refine ⟨neg_mem hz, g⁻¹, inv_mem hg, ?_⟩
    have h3 := cocycleGen_mul_sub_mem_augmentationSubgroup (r := r) (c := c) (T := T) hg g⁻¹
    rw [mul_inv_cancel, bd_one'] at h3
    have e : -z - bd p r c T g⁻¹ = -(z - bd p r c T g) + (0 - bd p r c T g - bd p r c T g⁻¹) := by abel
    rw [e]; exact add_mem (neg_mem hzg) h3

theorem lift_aug (hp : Function.Surjective p) (P : Subgroup Γ) (a : IntegralGroupRing₂ Γ) (ha : a ∈ AugmentationSubgroup₂ P (IntegralGroupRing₂ Γ)) :
    ∃ z ∈ CocycleCongruenceSubgroup₂ p r c T P, presentationAugmentation p r c T z = a := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨π, hπ, lam, rfl⟩ := hx
    have hgen : ∀ γ, o π • bd p r c T (sec hp γ) - bd p r c T (sec hp γ) + bd p r c T (sec hp π) ∈
        CocycleCongruenceSubgroup₂ p r c T P := fun γ => by
      refine ⟨add_mem (sub_mem ?_ ⟨_, presentationInclusion_globalCocycle _⟩) ⟨_, presentationInclusion_globalCocycle _⟩, sec hp π,
        (show p (sec hp π) ∈ P by rw [p_sec]; exact hπ), ?_⟩
      · rw [← presentationInclusion_globalCocycle, ← map_smul]; exact ⟨_, rfl⟩
      · rw [add_sub_cancel_right]; exact smul_sub_mem_augmentationSubgroup₂ hπ _
    have e : ∀ γ, presentationAugmentation p r c T (o π • bd p r c T (sec hp γ) - bd p r c T (sec hp γ) +
        bd p r c T (sec hp π)) = o π * o γ - o γ := fun γ => by
      rw [map_add, map_sub, map_smul, presentationAugmentation_cocycleGen, presentationAugmentation_cocycleGen, p_sec, p_sec, smul_eq_mul]; noncomm_ring
    refine ⟨∑ γ ∈ univ, lam.coeff γ • (o π • bd p r c T (sec hp γ) - bd p r c T (sec hp γ) +
      bd p r c T (sec hp π)), sum_mem fun γ _ => AddSubgroup.zsmul_mem _ (hgen γ) _, ?_⟩
    rw [map_sum]
    simp only [map_zsmul, e]
    conv_rhs => rw [groupRing_eq_sum_coeff_smul₂ lam]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [smul_sub, smul_eq_mul, mul_smul_comm]
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, hz, hzx⟩ := hx
    obtain ⟨z', hz', hzy⟩ := hy
    exact ⟨z + z', add_mem hz hz', by rw [map_add, hzx, hzy]⟩
  | neg x _ hx =>
    obtain ⟨z, hz, hzx⟩ := hx
    exact ⟨-z, neg_mem hz, by rw [map_neg, hzx]⟩

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]

theorem presentationInclusion_mem_augmentation_of_norm_zero (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (hrs : ∀ x, ∃ n, p n = 1 ∧ r n = x)
    (hinj : Function.Injective (bX p r c T)) (P : Subgroup Γ)
    (gloIP : ∀ g ∈ P.comap p, IsTransferImage p r (P.comap p) g 0 → g ∈ Subgroup.closure (CommutatorSet₃ (P.comap p) ∪
      {n | p n = 1 ∧ r n = 0} ∪ {x | x ∈ P.comap p ∧ ∃ j h, x = h * c j * h⁻¹}))
    (s : SpG p r) (hs : GroupRingNormElement₂ P • ιB p r c T s = 0) : ιB p r c T s ∈ AugmentationSubgroup₂ P (BB p r c T) := by
  have hmap : (P.comap p).map p = P := Subgroup.map_comap_eq_self_of_surjective hp P
  have nbL := AbstractTraceModEll.nb_of_satisfiesHigman (X := IntegralGroupRing₂ Γ) P TateCohomologyHigman.satisfiesHigman_groupRing
  have ha : presentationAugmentation p r c T (ιB p r c T s) ∈ AugmentationSubgroup₂ P (IntegralGroupRing₂ Γ) := nbL.2 _ (by rw [← map_smul, hs, map_zero])
  obtain ⟨z, ⟨⟨sz, hsz⟩, g, hg, hzg⟩, haz⟩ := lift_aug (r := r) (c := c) (T := T) hp P _ ha
  obtain ⟨x, hx⟩ := exists_eq_moduleGen_of_augmentation_eq_zero (c := c) (T := T) hp (s - sz) (by rw [map_sub, map_sub, hsz, haz, sub_self])
  have hsx : ιB p r c T s = bX p r c T x + z := by rw [← hx, map_sub, hsz]; abel
  have hN : GroupRingNormElement₂ P • (bX p r c T x + bd p r c T g) = 0 := by
    have h1 := norm_smul_eq_zero_of_mem_augmentationSubgroup hzg
    rw [hsx] at hs
    have : bX p r c T x + bd p r c T g = (bX p r c T x + z) - (z - bd p r c T g) := by abel
    rw [this, smul_sub, hs, h1, sub_zero]
  have ht : ∀ γ ∈ (P.comap p).map p, sec hp γ ∈ P.comap p ∧ p (sec hp γ) = γ := fun γ hγ =>
    ⟨by rw [Subgroup.mem_comap, p_sec]; rwa [hmap] at hγ, p_sec hp γ⟩
  have hv : IsTransferImage p r (P.comap p) g
      (∑ π ∈ univ.filter (· ∈ (P.comap p).map p), r (sec hp π * g * (sec hp (π * p g))⁻¹)) :=
    ⟨sec hp, ht, rfl⟩
  have hbd := norm_smul_cocycleGen_eq_transfer (c := c) (T := T) (P.comap p) hg hv
  rw [show GroupRingNormElement₂ ((P.comap p).map p) = GroupRingNormElement₂ P by rw [hmap]] at hbd
  have hxv : GroupRingNormElement₂ P • x + ∑ π ∈ univ.filter (· ∈ (P.comap p).map p),
      r (sec hp π * g * (sec hp (π * p g))⁻¹) = 0 :=
    hinj (by rw [map_add, map_smul, ← hbd, ← smul_add, hN, map_zero])
  obtain ⟨n, hn1, hn2⟩ := hrs x
  have hgn : p (g * n) = p g := by rw [map_mul, hn1, mul_one]
  have hpg : p g ∈ P := hg
  have hv0 : IsTransferImage p r (P.comap p) (g * n) 0 := by
    refine ⟨sec hp, ht, ?_⟩
    rw [hgn]
    have eterm : ∀ π ∈ univ.filter (· ∈ (P.comap p).map p),
        r (sec hp π * (g * n) * (sec hp (π * p g))⁻¹) =
        r (sec hp π * g * (sec hp (π * p g))⁻¹) + o (π * p g) • x := by
      intro π _
      have hA : p (sec hp π * g * (sec hp (π * p g))⁻¹) = 1 := by simp [p_sec]
      have hB : p (sec hp (π * p g) * n * (sec hp (π * p g))⁻¹) = 1 := by simp [p_sec, hn1]
      rw [show sec hp π * (g * n) * (sec hp (π * p g))⁻¹ = (sec hp π * g * (sec hp (π * p g))⁻¹) *
        (sec hp (π * p g) * n * (sec hp (π * p g))⁻¹) by group, r_mul hr hA hB, r_conj hr _ hn1, p_sec, hn2]
    have h2 : ∑ π ∈ univ.filter (· ∈ (P.comap p).map p), o (π * p g) • x = GroupRingNormElement₂ P • x := by
      rw [hmap, sum_reidx P hpg (fun π => o π • x), GroupRingNormElement₂, Finset.sum_smul]
    rw [Finset.sum_congr rfl eterm, Finset.sum_add_distrib, h2, add_comm, hxv]
  have hcl := gloIP (g * n) (mul_mem hg (show n ∈ P.comap p by
    rw [Subgroup.mem_comap, hn1]; exact one_mem _)) hv0
  have hbdgn := cocycleGen_mem_augmentationSubgroup_of_mem_closure (c := c) (T := T) P _ hcl
  rw [bd_mul, bd_ker _ hn1, hn2] at hbdgn
  rw [hsx]
  have e : bX p r c T x + z = (bd p r c T g + o (p g) • bX p r c T x) - (o (p g) • bX p r c T x -
      bX p r c T x) + (z - bd p r c T g) := by abel
  rw [e]; exact add_mem (sub_mem hbdgn (smul_sub_mem_augmentationSubgroup₂ hpg _)) hzg

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]

theorem exists_augmentationSubgroup_inrCoordinate_eq (hc2 : ∀ j, c j * c j = 1) (P : Subgroup Γ) (j : R) (x : IntegralGroupRing₂ Γ)
    (hx : x ∈ AddSubgroup.closure {z | ∃ g ∈ P, ∃ ν : IntegralGroupRing₂ Γ,
      z = o g • (ν * (1 + o (p (c j)))) - ν * (1 + o (p (c j)))}) :
    ∃ y ∈ AugmentationSubgroup₂ P (BB p r c T), qj p r c T hc2 j y = x ∧ (∀ i, qT p r c T i y = 0) ∧
      ∀ j', j' ≠ j → qj p r c T hc2 j' y = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨g, hg, ν, rfl⟩ := hz
    refine ⟨o g • (ν • bb p r c T (Sum.inr j)) - ν • bb p r c T (Sum.inr j), smul_sub_mem_augmentationSubgroup₂ hg _, ?_, ?_, ?_⟩
    · rw [map_sub, map_smul, map_smul, inrCoordinate_basis, if_pos rfl]; simp only [smul_eq_mul]
    · intro i; simp [inlCoordinate_basis]
    · intro j' hj'
      rw [map_sub, map_smul, map_smul, inrCoordinate_basis, if_neg (fun h => hj' (Sum.inr_injective h).symm)]
      simp
  | zero => exact ⟨0, zero_mem _, map_zero _, fun i => map_zero _, fun j' _ => map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨y1, h1, e1, t1, s1⟩ := hx
    obtain ⟨y2, h2, e2, t2, s2⟩ := hy
    exact ⟨y1 + y2, add_mem h1 h2, by rw [map_add, e1, e2], fun i => by rw [map_add, t1, t2, add_zero],
      fun j' hj' => by rw [map_add, s1 j' hj', s2 j' hj', add_zero]⟩
  | neg x _ hx =>
    obtain ⟨y1, h1, e1, t1, s1⟩ := hx
    exact ⟨-y1, neg_mem h1, by rw [map_neg, e1], fun i => by rw [map_neg, t1, neg_zero],
      fun j' hj' => by rw [map_neg, s1 j' hj', neg_zero]⟩

theorem mem_augmentation_of_norm_eq_zero (hp : Function.Surjective p) (hr : Eqv p ⊤ r) (hrs : ∀ x, ∃ n, p n = 1 ∧ r n = x)
    (hc2 : ∀ j, c j * c j = 1) (hne : ∀ j, p (c j) ≠ 1) (hinj : Function.Injective (bX p r c T))
    (P : Subgroup Γ)
    (gloIP : ∀ g ∈ P.comap p, IsTransferImage p r (P.comap p) g 0 → g ∈ Subgroup.closure (CommutatorSet₃ (P.comap p) ∪
      {n | p n = 1 ∧ r n = 0} ∪ {x | x ∈ P.comap p ∧ ∃ j h, x = h * c j * h⁻¹}))
    (b : BB p r c T) (hb : GroupRingNormElement₂ P • b = 0) : b ∈ AugmentationSubgroup₂ P (BB p r c T) := by
  have nbL := AbstractTraceModEll.nb_of_satisfiesHigman (X := IntegralGroupRing₂ Γ) P TateCohomologyHigman.satisfiesHigman_groupRing
  have hyT : ∀ i, qT p r c T i b • bb p r c T (Sum.inl i) ∈ AugmentationSubgroup₂ P (BB p r c T) := fun i =>
    map_mem_augmentationSubgroup₂ (LinearMap.toSpanSingleton (IntegralGroupRing₂ Γ) (BB p r c T) (bb p r c T (Sum.inl i)))
      (nbL.2 (qT p r c T i b) (by rw [← map_smul, hb, map_zero]))
  set b1 := b - ∑ i, qT p r c T i b • bb p r c T (Sum.inl i) with hyp366
  have hT1 : ∀ i, qT p r c T i b1 = 0 := fun i => by
    rw [hyp366, map_sub, map_sum]
    simp [inlCoordinate_basis]
  have hN1 : GroupRingNormElement₂ P • b1 = 0 := by
    rw [hyp366, smul_sub, hb, norm_smul_eq_zero_of_mem_augmentationSubgroup (sum_mem fun i _ => hyT i), sub_zero]
  have hyR : ∀ j, ∃ y ∈ AugmentationSubgroup₂ P (BB p r c T), qj p r c T hc2 j y = qj p r c T hc2 j b1 ∧
      (∀ i, qT p r c T i y = 0) ∧ ∀ j', j' ≠ j → qj p r c T hc2 j' y = 0 := fun j => by
    have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
    exact exists_augmentationSubgroup_inrCoordinate_eq hc2 P j _ (R1 hδ (hne j) P (inrCoordinate_mem_rightInvariantSubmodule hc2 j b1) (by rw [← map_smul, hN1, map_zero]))
  choose y hyCP hyj hyT' hyj' using hyR
  set b2 := b1 - ∑ j, y j with hyp367
  have hT2 : ∀ i, qT p r c T i b2 = 0 := fun i => by
    rw [hyp367, map_sub, map_sum, hT1]
    simp [hyT']
  have hR2 : ∀ j, qj p r c T hc2 j b2 = 0 := fun j => by
    rw [hyp367, map_sub, map_sum, Finset.sum_eq_single j (fun j' _ hne' => hyj' j' j (fun h => hne' h.symm))
      (fun h => absurd (mem_univ j) h), hyj, sub_self]
  have hN2 : GroupRingNormElement₂ P • b2 = 0 := by
    rw [hyp367, smul_sub, hN1, norm_smul_eq_zero_of_mem_augmentationSubgroup (sum_mem fun j _ => hyCP j), sub_zero]
  obtain ⟨s, hs⟩ := mem_range_of_coordinates_eq_zero hc2 hne b2 hT2 hR2
  have hsCP := presentationInclusion_mem_augmentation_of_norm_zero hp hr hrs hinj P gloIP s (by rw [hs]; exact hN2)
  rw [hs] at hsCP
  have e : b = b2 + ∑ j, y j + ∑ i, qT p r c T i b • bb p r c T (Sum.inl i) := by
    rw [hyp367, hyp366]; abel
  rw [e]
  exact add_mem (add_mem hsCP (sum_mem fun j _ => hyCP j)) (sum_mem fun i _ => hyT i)

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology

theorem nBB (h : T.SplittingQuotientExistence) : T.CohomologicallyTrivialModule := by
  intro l Γ H _ _ _ p X J Kx Y T R _ _ _ _ _ _ _ _ _ r Φ κ pr U D y ρ c hF P
  have hp := hF.surj
  have hr := hF.eqv
  have hc2 := hF.c_sq
  have hne := hF.c_ne
  have hinj := (h Γ H X R T p r c (fun j => p (c j)) (fun _ => rfl) hp hr hc2 hne).1
  have hmap : ((P : Subgroup Γ).comap p).map p = P := Subgroup.map_comap_eq_self_of_surjective hp _
  have hker : p.ker ≤ (P : Subgroup Γ).comap p := fun n hn => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hn]; exact one_mem _
  have hpg : IsPGroup l (((P : Subgroup Γ).comap p).map p) := by rw [hmap]; exact P.isPGroup'
  exact ⟨fun b hb => GroupRingCoefficients₂.exists_norm_eq_of_invariant hp hr hF.r_surj hc2 hne hinj P
      (fun x hx => hF.globalRecSurjective _ hker hpg x fun s hs => hx _ hs) hF.ind b hb,
    fun b hb => GroupRingCoefficients₂.mem_augmentation_of_norm_eq_zero hp hr hF.r_surj hc2 hne hinj P
      (fun g hg hv => hF.globalRecInjective _ hker hpg g hg hv) b hb⟩

end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

namespace PolarisedDeformation.GreenbergWilesCohomology
theorem build' : T.Build := build (nBB existsBoundaryModule_holds₂)
theorem greenberg_wiles_inequality : GreenbergWilesInequality := gw algebraicDualityBound_greenbergWiles build' formAll objEx finHom recipNeg dualCocyclesOfKummerGenerators_holds
theorem obstruction_bound_odd : LiftingObstructions := ob algOb' build' formAll objEx existsBoundaryModule_holds₂ equivariantHomEqDualInvariants_holds greenberg_wiles_inequality
end PolarisedDeformation.GreenbergWilesCohomology
end
