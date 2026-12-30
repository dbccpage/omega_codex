import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.UnramifiedFrobenius
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius 
namespace PadicSections.G.AugmentationDecomposition
variable {O : Type} [CommRing O] {Γ Γ' T B : Type} [Group Γ] [Group Γ'] [Ring T] [Algebra O T] [Ring B] [Algebra O B]
variable (O) in
def monoidAlgebraLiftUnits (m : Γ →* Tˣ) : MonoidAlgebra O Γ →ₐ[O] T := MonoidAlgebra.lift O T Γ ((Units.coeHom T).comp m)
theorem mp_eq (m : Γ →* Tˣ) (u : MonoidAlgebra O Γ) : mp O m u = monoidAlgebraLiftUnits O m u := by
  rw [monoidAlgebraLiftUnits, MonoidAlgebra.lift_apply]; rfl
@[simp] theorem monoidAlgebraLiftUnits_single (m : Γ →* Tˣ) (g : Γ) (c : O) : monoidAlgebraLiftUnits O m (MonoidAlgebra.single g c) = c • (m g : T) := by
  simp [monoidAlgebraLiftUnits]
theorem map_augmentationPower {m : Γ →* Tˣ} {m' : Γ →* Bˣ} (f : T →ₐ[O] B) (hf : ∀ g, f (m g) = m' g) (k : ℕ) :
    (AugmentationPower O m k).map f.toLinearMap = AugmentationPower O m' k := by
  rw [AugmentationPower, AugmentationPower, Submodule.map_pow, Submodule.map_span, ← Set.range_comp]
  congr 3; ext g; simp [hf]
theorem ik_comp_hom_le (m : Γ →* Tˣ) (φ : Γ' →* Γ) (k : ℕ) : AugmentationPower O (m.comp φ) k ≤ AugmentationPower O m k := by
  unfold AugmentationPower
  apply pow_le_pow_left'
  apply Submodule.span_mono
  rintro _ ⟨g, rfl⟩; exact ⟨φ g, rfl⟩
theorem ik_eq_bot_of_le {m : Γ →* Tˣ} {k n : ℕ} (h : AugmentationPower O m k = ⊥) (hk : k ≤ n) : AugmentationPower O m n = ⊥ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold AugmentationPower at *
  rw [pow_add, h, Submodule.bot_mul]
theorem map_of (m : Γ →* Tˣ) (k : ℕ) :
    (AugmentationPower O (MonoidAlgebra.of O Γ).toHomUnits k).map (monoidAlgebraLiftUnits O m).toLinearMap = AugmentationPower O m k :=
  map_augmentationPower _ (fun g => by simp) k
theorem ik_eq_bot_of_tg {m : Γ →* Tˣ} {n : ℕ} (h : IsTruncatedGroupRing O m n) : AugmentationPower O m n = ⊥ := by
  rw [← map_of, eq_bot_iff]
  rintro _ ⟨u, hu, rfl⟩
  have := (h.2.2.2.1 u).2 hu
  rwa [mp_eq] at this
theorem algHom_monoidAlgebraLiftUnits {m : Γ →* Tˣ} {m' : Γ →* Bˣ} (f : T →ₐ[O] B) (hf : ∀ g, f (m g) = m' g) (u : MonoidAlgebra O Γ) :
    f (monoidAlgebraLiftUnits O m u) = monoidAlgebraLiftUnits O m' u := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single g c => simp [hf]
theorem monoidAlgebraLiftUnits_mapDomain (m : Γ →* Tˣ) (φ : Γ' →* Γ) (u : MonoidAlgebra O Γ') :
    monoidAlgebraLiftUnits O m (MonoidAlgebra.mapDomainAlgHom O O φ u) = monoidAlgebraLiftUnits O (m.comp φ) u := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single g c => simp
theorem surj {m : Γ →* Tˣ} {n : ℕ} (h : IsTruncatedGroupRing O m n) : Function.Surjective (monoidAlgebraLiftUnits O m) := fun t => by
  obtain ⟨u, hu⟩ := h.2.2.1 t; exact ⟨u, by rw [← mp_eq, hu]⟩
theorem factor {m : Γ →* Tˣ} {n : ℕ} (h : IsTruncatedGroupRing O m n) (m' : Γ →* Bˣ) (h' : AugmentationPower O m' n = ⊥) :
    ∃ f : T →ₐ[O] B, ∀ g, f (m g) = m' g := by
  have hk : RingHom.ker (monoidAlgebraLiftUnits O m).toRingHom ≤ RingHom.ker (monoidAlgebraLiftUnits O m').toRingHom := by
    intro u hu
    have h1 := (h.2.2.2.1 u).1 (by rw [mp_eq]; exact hu)
    have h2 : monoidAlgebraLiftUnits O m' u ∈ AugmentationPower O m' n := by rw [← map_of]; exact ⟨u, h1, rfl⟩
    rw [h'] at h2; exact h2
  let f := RingHom.liftOfSurjective (monoidAlgebraLiftUnits O m).toRingHom (surj h) ⟨(monoidAlgebraLiftUnits O m').toRingHom, hk⟩
  have hf : ∀ u, f (monoidAlgebraLiftUnits O m u) = monoidAlgebraLiftUnits O m' u := fun u =>
    RingHom.liftOfSurjective_comp_apply (monoidAlgebraLiftUnits O m).toRingHom (surj h) ⟨(monoidAlgebraLiftUnits O m').toRingHom, hk⟩ u
  refine ⟨⟨f, fun c => ?_⟩, fun g => ?_⟩
  · have := hf (algebraMap _ _ c)
    rw [AlgHom.commutes, AlgHom.commutes] at this; exact this
  · have := hf (MonoidAlgebra.single g 1)
    simpa using this
theorem Cm_map (f : T →ₐ[O] B) {z : T} (hz : z ∈ CommutatorSubmodule O T) : f z ∈ CommutatorSubmodule O B := by
  have : CommutatorSubmodule O T ≤ (CommutatorSubmodule O B).comap f.toLinearMap := by
    rw [CommutatorSubmodule, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    exact Submodule.subset_span ⟨f a, f b, by simp⟩
  exact this hz
theorem Cm_comm {S : Type} [CommRing S] [Algebra O S] {z : S} (hz : z ∈ CommutatorSubmodule O S) : z = 0 := by
  have : CommutatorSubmodule O S ≤ ⊥ := by
    rw [CommutatorSubmodule, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    simp [mul_comm]
  exact this hz
theorem groupRingFrobenius_add (si : O ≃+* O) (N : ℕ) (a b : MonoidAlgebra O Γ) : MonoidAlgebraFrobeniusPower O si N (a + b) = MonoidAlgebraFrobeniusPower O si N a + MonoidAlgebraFrobeniusPower O si N b := by
  unfold MonoidAlgebraFrobeniusPower
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> simp [MonoidAlgebra.single_add]
theorem groupRingFrobenius_single (si : O ≃+* O) (N : ℕ) (g : Γ) (c : O) :
    MonoidAlgebraFrobeniusPower O si N (MonoidAlgebra.single g c) = MonoidAlgebra.single (g ^ N) (si c) := by
  unfold MonoidAlgebraFrobeniusPower
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]; simp
theorem Am_push (si : O ≃+* O) (l j : ℕ) (φ : Γ →* Γ') {u a : MonoidAlgebra O Γ} (h : IsFrobeniusPowerQuotient O si l j u a) :
    IsFrobeniusPowerQuotient O si l j (MonoidAlgebra.mapDomainAlgHom O O φ u) (MonoidAlgebra.mapDomainAlgHom O O φ a) := by
  have h1 := Cm_map (MonoidAlgebra.mapDomainAlgHom O O φ) h
  have h2 : ∀ v, MonoidAlgebra.mapDomainAlgHom O O φ (MonoidAlgebraFrobeniusPower O si l v) = MonoidAlgebraFrobeniusPower O si l (MonoidAlgebra.mapDomainAlgHom O O φ v) := by
    intro v
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebraFrobeniusPower]
    | add a b ha hb => rw [map_add, groupRingFrobenius_add, groupRingFrobenius_add, map_add, ha, hb]
    | single g c => simp [groupRingFrobenius_single]
  rw [map_sub, map_sub, h2, map_pow, map_pow, map_smul] at h1
  exact h1
theorem gen_mem (m : Γ →* Tˣ) (g : Γ) : (m g : T) - 1 ∈ AugmentationPower O m 1 := by
  rw [AugmentationPower, pow_one]; exact Submodule.subset_span ⟨g, rfl⟩
theorem mul_mem2 {m : Γ →* Tˣ} {a b : T} (ha : a ∈ AugmentationPower O m 1) (hb : b ∈ AugmentationPower O m 1) : a * b ∈ AugmentationPower O m 2 := by
  rw [AugmentationPower, pow_one] at ha hb; rw [AugmentationPower, pow_two]; exact Submodule.mul_mem_mul ha hb
theorem aug_mem (m : Γ →* Tˣ) (u : MonoidAlgebra O Γ) :
    monoidAlgebraLiftUnits O m u - (u.coeff.sum fun _ c => c) • (1 : T) ∈ AugmentationPower O m 1 := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (by simp), map_add, add_smul]
    convert add_mem ha hb using 1; abel
  | single g c =>
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl, monoidAlgebraLiftUnits_single, ← smul_sub]
    exact Submodule.smul_mem _ _ (gen_mem m g)
theorem mul_mem1 {m : Γ →* Tˣ} {n : ℕ} (h : IsTruncatedGroupRing O m n) (t : T) {y : T} (hy : y ∈ AugmentationPower O m 1) : t * y ∈ AugmentationPower O m 1 := by
  obtain ⟨u, rfl⟩ := surj h t
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, add_mul]; exact add_mem ha hb
  | single g c =>
    rw [monoidAlgebraLiftUnits_single, smul_mul_assoc]
    apply Submodule.smul_mem
    have hy' := hy
    rw [AugmentationPower, pow_one] at hy'
    clear hy
    induction hy' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      convert sub_mem (gen_mem (O := O) m (g * k)) (gen_mem m g) using 1
      simp [mul_sub]
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
theorem one_mul_mem {m : Γ →* Tˣ} {n : ℕ} (h : IsTruncatedGroupRing O m n) {u v : T} (hu : u - 1 ∈ AugmentationPower O m 1) (hv : v - 1 ∈ AugmentationPower O m 1) :
    u * v - 1 ∈ AugmentationPower O m 1 := by
  convert add_mem (mul_mem1 h u hv) hu using 1; noncomm_ring
theorem unit_of {m : Γ →* Tˣ} {n : ℕ} (h : IsTruncatedGroupRing O m n) {u : T} (hu : u - 1 ∈ AugmentationPower O m 1) :
    ∃ U : Tˣ, U.1 = u ∧ (U⁻¹).1 - 1 ∈ AugmentationPower O m 1 := by
  have h1 : (u - 1) ^ n ∈ AugmentationPower O m n := by
    rw [AugmentationPower, pow_one] at hu; exact Submodule.pow_mem_pow _ hu n
  rw [ik_eq_bot_of_tg h] at h1
  have h2 : IsUnit u := by simpa using (IsNilpotent.isUnit_add_one ⟨n, h1⟩)
  obtain ⟨U, rfl⟩ := h2
  refine ⟨U, rfl, ?_⟩
  convert neg_mem (mul_mem1 h (U⁻¹).1 hu) using 1; simp [mul_sub]
theorem decomp {m : Γ →* Tˣ} {n : ℕ} (h : IsTruncatedGroupRing O m n) {κ : Type} [Fintype κ] (x : κ → Γ)
    (hx : Subgroup.closure (Set.range x) = ⊤) (t : T) :
    ∃ (c₀ : O) (c : κ → O) (z : T), z ∈ AugmentationPower O m 2 ∧ t = c₀ • (1 : T) + ∑ k, c k • ((m (x k) : T) - 1) + z := by
  let S := Submodule.span O (Set.range fun k => (m (x k) : T) - 1) ⊔ AugmentationPower O m 2
  have h1 : ∀ g, (m g : T) - 1 ∈ S := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range x) := by rw [hx]; trivial
    induction hg using Subgroup.closure_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact Submodule.mem_sup_left (Submodule.subset_span ⟨k, rfl⟩)
    | one => simp
    | mul a b _ _ ha hb =>
      convert add_mem (add_mem ha hb) (Submodule.mem_sup_right (mul_mem2 (gen_mem (O := O) m a) (gen_mem m b))) using 1
      rw [map_mul, Units.val_mul]; noncomm_ring
    | inv a _ ha =>
      convert sub_mem (neg_mem ha) (Submodule.mem_sup_right (mul_mem2 (gen_mem (O := O) m a⁻¹) (gen_mem m a))) using 1
      simp [mul_sub, sub_mul]
  have h2 : AugmentationPower O m 1 ≤ S := by
    rw [AugmentationPower, pow_one, Submodule.span_le]; rintro _ ⟨g, rfl⟩; exact h1 g
  obtain ⟨u, rfl⟩ := surj h t
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (h2 (aug_mem m u))
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 hy
  exact ⟨_, c, z, hz, by rw [add_assoc, e]; exact (add_sub_cancel _ _).symm⟩
end PadicSections.G.AugmentationDecomposition
