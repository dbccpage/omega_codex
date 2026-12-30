import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
open Matrix
namespace ArtinSoluble.L.Crys.CrystallineAscent
variable {G G' R ν ι : Type} [Group G] [Group G'] [CommRing R] [Fintype ν] [DecidableEq ν] {ρ ρ' : MatRep G ν R}
  {h h' : G → ν → R} {z η : G} {ζ ζ' : R} {l e : ν → R}

def Coc (ρ : G → Matrix ν ν R) : Submodule R (G → ν → R) where
  carrier := {h | ∀ a b, h (a * b) = h a + ρ a *ᵥ h b}
  zero_mem' := by simp
  add_mem' x y a b := by simp only [Pi.add_apply, x a b, y a b, mulVec_add]; abel
  smul_mem' c _ x a b := by simp [x a b, mulVec_smul]

def Cob (ρ : ι → Matrix ν ν R) : Submodule R (ι → ν → R) where
  carrier := {h | ∃ t, ∀ g, h g = ρ g *ᵥ t - t}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨s, x⟩ ⟨t, y⟩ => ⟨s + t, fun g => by simp only [Pi.add_apply, x, y, mulVec_add]; abel⟩
  smul_mem' := fun c _ ⟨t, x⟩ => ⟨c • t, by simp [x, mulVec_smul, smul_sub]⟩

theorem cob_le : Cob ρ ≤ Coc ρ := fun h ⟨t, x⟩ a b => by simp [x, mulVec_sub]

theorem cocycle_apply_one₂ (c : h ∈ Coc ρ) : h 1 = 0 := by simpa using c 1 1

theorem cocycle_apply_conj₃ (c : h ∈ Coc ρ) (a g) : h (a * g * a⁻¹) = ρ a *ᵥ h g - (ρ (a * g * a⁻¹) *ᵥ h a - h a) := by
  have := c (a * g * a⁻¹) a
  rw [inv_mul_cancel_right, c] at this
  linear_combination -this

theorem conj_one (t : ρ η = 1) (a) : ρ (a * η * a⁻¹) = 1 := by rw [map_mul, map_mul, t, mul_one, ← map_mul]; simp

theorem cocycle_conj_eq_mulVec (c : h ∈ Coc ρ) (t : ρ η = 1) (a) : h (a * η * a⁻¹) = ρ a *ᵥ h η := by
  rw [cocycle_apply_conj₃ c, conj_one t]; simp

@[simp] theorem inv_mul (ρ : MatRep G ν R) (g) : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul]; simp
@[simp] theorem mul_inv (ρ : MatRep G ν R) (g) : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul]; simp

theorem mulVec_inj (ρ : MatRep G ν R) (g) : Function.Injective (ρ g *ᵥ ·) := fun x y e => by
  simpa using congrArg (ρ g⁻¹ *ᵥ ·) e

def core (z : G) : Subgroup G := ⁅Subgroup.normalClosure {z}, Subgroup.normalClosure {z}⁆

instance : (core z).Normal := Subgroup.commutator_normal ..

theorem map_core (f : G →* G') (h : η ∈ core z) : f η ∈ core (f z) := by
  have : Subgroup.normalClosure {z} ≤ (Subgroup.normalClosure {f z}).comap f :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (Subgroup.subset_normalClosure rfl))
  refine (Subgroup.commutator_le (H₃ := (core (f z)).comap f)).2 (fun a ha b hb => ?_) h
  rw [Subgroup.mem_comap, map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (this ha) (this hb)

theorem triv (hz : ρ z = ζ • 1) (h : η ∈ core z) : ρ η = 1 := by
  have : Subgroup.normalClosure {ρ.toHomUnits z} ≤ .center _ := Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.2 (Subgroup.mem_center_iff.2 fun g => Units.ext (by simp [hz])))
  exact congrArg Units.val ((Subgroup.commutator_le (H₃ := ⊥)).2 (fun a _ b hb =>
    commutatorElement_eq_one_iff_mul_comm.2 (Subgroup.mem_center_iff.1 (this hb) a)) (map_core ρ.toHomUnits h))

theorem sah_lemma_mem_coboundaries (hz : ρ z = ζ • 1) (u : IsUnit (ζ - 1)) (c : h ∈ Coc ρ) (h0 : ∀ η ∈ core z, h η = 0) : h ∈ Cob ρ := by
  have b : (fun g => ρ g *ᵥ h z - h z) ∈ Cob ρ := ⟨_, fun _ => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (ζ - 1) • h - fun g => ρ g *ᵥ h z - h z := ⟨_, rfl⟩
  have c' : k ∈ Coc ρ := hk ▸ sub_mem (Submodule.smul_mem _ _ c) (cob_le b)
  have kz : k z = 0 := by simp [hk, hz, smul_mulVec, sub_smul]
  have key (g) (o : k (z⁻¹ * g⁻¹ * z⁻¹⁻¹ * g⁻¹⁻¹) = 0) : k g = 0 := by
    have := c' (g * z) (z⁻¹ * g⁻¹ * z⁻¹⁻¹ * g⁻¹⁻¹)
    rw [o, show g * z * (z⁻¹ * g⁻¹ * z⁻¹⁻¹ * g⁻¹⁻¹) = z * g by group, c', c', kz] at this
    exact u.smul_eq_zero.1 (by simpa [hz, smul_mulVec, sub_smul, sub_eq_zero] using this)
  have m : z⁻¹ ∈ Subgroup.normalClosure {z} := inv_mem (Subgroup.subset_normalClosure rfl)
  have k0 (η) (m : η ∈ core z) : k η = 0 := by simp [hk, h0 η m, triv hz m]
  have : k = 0 := funext fun g => key _ (key _ (k0 _ (Subgroup.commutator_mem_commutator m (inv_mem
    (Subgroup.commutator_le_left _ ⊤ (Subgroup.commutator_mem_commutator m (Subgroup.mem_top g⁻¹)))))))
  rw [hk, sub_eq_zero] at this
  exact ((Cob ρ).smul_mem_iff_of_isUnit u).1 (this ▸ b)

omit [DecidableEq ν] in
theorem of_spans {f : ι → Matrix ν ν R} (s : Submodule.span R (.range f) = ⊤) {v} (h : ∀ g, l ⬝ᵥ f g *ᵥ v = 0) (M) : l ⬝ᵥ M *ᵥ v = 0 := by
  have : M ∈ Submodule.span R (.range f) := s ▸ trivial
  induction this using Submodule.span_induction with
  | mem _ m => obtain ⟨g, rfl⟩ := m; exact h g
  | zero => simp
  | add _ _ _ _ a b => simp [add_mulVec, a, b]
  | smul _ _ _ a => simp [smul_mulVec, a]

theorem right_zero {f : ι → Matrix ν ν R} (s : Submodule.span R (.range f) = ⊤) (o : l ⬝ᵥ e = 1) (v) (h : ∀ g, l ⬝ᵥ f g *ᵥ v = 0) : v = 0 :=
  funext fun i => by simpa [vecMulVec_mulVec, o] using of_spans s h (vecMulVec e (Pi.single i 1))

theorem left_zero {f : ι → Matrix ν ν R} (s : Submodule.span R (.range f) = ⊤) (o : l ⬝ᵥ e = 1) (v) (h : ∀ g, v ⬝ᵥ f g *ᵥ e = 0) : v = 0 :=
  funext fun i => by simpa [vecMulVec_mulVec, o] using of_spans s h (vecMulVec (Pi.single i 1) l)

theorem sees (hz : ρ z = ζ • 1) (u : IsUnit (ζ - 1)) (irr : ∀ v, (∀ g, l ⬝ᵥ ρ g *ᵥ v = 0) → v = 0) (c : h ∈ Coc ρ)
    (h0 : ∀ η ∈ core z, l ⬝ᵥ h η = 0) : h ∈ Cob ρ :=
  sah_lemma_mem_coboundaries hz u c fun η m => irr _ fun g => cocycle_conj_eq_mulVec c (triv hz m) g ▸ h0 _ (Subgroup.Normal.conj_mem inferInstance η m g)

theorem sees_twist (hz : ρ z = ζ • 1) (hz' : ρ' z = ζ' • 1) (u : IsUnit (ζ - 1))
    (irr : ∀ v, (∀ g, ρ' g = ρ g → l ⬝ᵥ ρ g *ᵥ v = 0) → v = 0) {s} {a : R} (hs : ρ' s = a • ρ s) (ua : IsUnit (a - 1))
    (c : h ∈ Coc ρ) (c' : h' ∈ Coc ρ') (h0 : ∀ η ∈ core z, l ⬝ᵥ h η = l ⬝ᵥ h' η) : h ∈ Cob ρ := by
  have n := Subgroup.Normal.conj_mem (H := core z) inferInstance
  have (η) (m : η ∈ core z) : h' η = h η := sub_eq_zero.1 (irr _ fun g e => by
    have := h0 _ (n η m g)
    rw [cocycle_conj_eq_mulVec c (triv hz m), cocycle_conj_eq_mulVec c' (triv hz' m), e] at this
    simp [mulVec_sub, this])
  refine sah_lemma_mem_coboundaries hz u c fun η m => mulVec_inj ρ s ?_
  have e := this _ (n η m s)
  rw [cocycle_conj_eq_mulVec c (triv hz m), cocycle_conj_eq_mulVec c' (triv hz' m), this η m, hs, smul_mulVec] at e
  exact (ua.smul_eq_zero.1 (by simp [sub_smul, e])).trans (mulVec_zero _).symm

structure Aff (z : G) (ζ : R) (F f : G → R) : Prop where
  eq : ∀ η ∈ core z, F η = f η + F 1
  mul : ∀ η ∈ core z, ∀ g, f (η * g) = f η + f g
  conj : ∀ η ∈ core z, f (z * η * z⁻¹) = ζ * f η

theorem aff (c : h ∈ Coc ρ) (θ : G' →* G) {z} (hz : ρ (θ z) = ζ • 1) (l γ) :
    Aff z ζ (fun η => l ⬝ᵥ h (θ (η * γ))) fun η => l ⬝ᵥ h (θ η) where
  eq η m := by simp [c _ _, triv hz (map_core θ m)]
  mul η m g := by simp [c _ _, triv hz (map_core θ m)]
  conj η m := by simp [cocycle_conj_eq_mulVec c (triv hz (map_core θ m)), hz, smul_mulVec]

theorem Aff.smul {F f : G → R} (h : Aff z ζ F f) (a : R) : Aff z ζ (fun η => a * F η) fun η => a * f η :=
  ⟨fun η m => by rw [h.eq η m, mul_add], fun η m g => by rw [h.mul η m, mul_add], fun η m => by rw [h.conj η m, mul_left_comm]⟩

theorem polar [Fintype ι] {F f B b : ι → G → R} (hf : ∀ i, Aff z ζ (F i) (f i)) (hb : ∀ i, Aff z ζ' (B i) (b i)) (u : IsUnit (ζ - ζ'))
    (h : ∀ η ∈ core z, ∑ i, F i η * B i η = 0) {x y} (hx : x ∈ core z) (hy : y ∈ core z) : ∑ i, f i x * b i y = 0 := by
  have key (x) (hx : x ∈ core z) : ∑ i, f i x * b i y + ∑ i, b i x * f i y = 0 := by
    have : ∑ i, (F i (x * y) * B i (x * y) - F i x * B i x - F i y * B i y + F i 1 * B i 1) = 0 := by
      simp [Finset.sum_add_distrib, h, hx, hy, mul_mem hx hy]
    rw [← this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hf i).eq _ (mul_mem hx hy), (hb i).eq _ (mul_mem hx hy), (hf i).mul _ hx, (hb i).mul _ hx, (hf i).eq _ hx, (hb i).eq _ hx,
      (hf i).eq _ hy, (hb i).eq _ hy]
    ring
  have := key _ (Subgroup.Normal.conj_mem inferInstance x hx z)
  simp only [(hf _).conj _ hx, (hb _).conj _ hx] at this
  simp only [mul_assoc, ← Finset.mul_sum] at this
  exact u.mul_right_eq_zero.1 (by linear_combination this - ζ' * key x hx)

end ArtinSoluble.L.Crys.CrystallineAscent
