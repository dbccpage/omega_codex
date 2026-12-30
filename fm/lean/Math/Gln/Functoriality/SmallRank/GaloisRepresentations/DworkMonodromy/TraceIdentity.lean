import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.M.MonodromyTraceIdentity

theorem mem_Gal_cyc {N : ℕ} {σ : G} (h : ∀ z : Qb, z ^ N = 1 → σ z = z) : σ ∈ Gal (cyc N) := by
  have := (forall_mem_adjoin_smul_eq_self_iff ℚ (S := {z : Qb | z ^ N = 1}) σ).2 (fun z hz => h z hz)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 this

theorem pow_val {N : ℕ} (hN : 0 < N) {z : Qb} (hz : z ^ N = 1) (m : ℕ) : z ^ ((m : ZMod N)).val = z ^ m := by
  haveI : NeZero N := ⟨hN.ne'⟩
  rw [ZMod.val_natCast, ← pow_eq_pow_mod m hz]

theorem exists_pow_act {N : ℕ} (hN : 0 < N) (a : G) : ∃ r : ℕ, ∀ z : Qb, z ^ N = 1 → a z = z ^ r := by
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 : (a ζ) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨r, -, hr⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨r, fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, ← hr, ← pow_mul, ← pow_mul, mul_comm]

theorem comm_root {N : ℕ} (hN : 0 < N) (a b : G) {z : Qb} (hz : z ^ N = 1) : a (b z) = b (a z) := by
  obtain ⟨r, hr⟩ := exists_pow_act hN a
  obtain ⟨s, hs⟩ := exists_pow_act hN b
  rw [hs z hz, map_pow, hr z hz, hs _ (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow])]

theorem exists_tau {N u : ℕ} (hN : 0 < N) (hu : Nat.Coprime u N) :
    ∃ τ : G, ∀ z : Qb, z ^ N = 1 → τ z = z ^ u := by
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 := hζ.pow_of_coprime u hu
  have h2 : minpoly ℚ ζ = minpoly ℚ (ζ ^ u) := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hN, ← Polynomial.cyclotomic_eq_minpoly_rat h1 hN]
  have h3 : IsConjRoot ℚ ζ (ζ ^ u) := h2
  obtain ⟨τ, hτ⟩ := (isConjRoot_iff_exists_algEquiv).1 h3.symm
  refine ⟨τ, fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, hτ, ← pow_mul, ← pow_mul, mul_comm]

section
variable {N n u : ℕ}

theorem u_pow_n (hpar : Par N n u) : (u : ZMod N) ^ n = 1 := by
  rw [← hpar.ord]; exact pow_orderOf_eq_one _

theorem u_unit (hpar : Par N n u) : IsUnit (u : ZMod N) :=
  IsUnit.of_pow_eq_one (u_pow_n hpar) hpar.np.pos.ne'

theorem u_coprime (hpar : Par N n u) : Nat.Coprime u N := (ZMod.isUnit_iff_coprime u N).1 (u_unit hpar)

theorem sum_u (hpar : Par N n u) : ∑ j ∈ Finset.range n, (u : ZMod N) ^ j = 0 := by
  have h1 := mul_neg_geom_sum (u : ZMod N) n
  rw [u_pow_n hpar, sub_self] at h1
  have h2 := hpar.unit 1 one_pos hpar.np.one_lt
  rw [pow_one] at h2
  exact (h2.mul_right_eq_zero).1 h1

theorem sum_zmod [NeZero N] (hpar : Par N n u) : ∑ k : ZMod N, k = 0 := by
  have h1 : ∑ k : ZMod N, k = ∑ k : ZMod N, -k := (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun k => k)).symm
  rw [Finset.sum_neg_distrib] at h1
  have h2 : (2 : ZMod N) * ∑ k : ZMod N, k = 0 := by linear_combination h1
  obtain ⟨m, hm⟩ := hpar.odd
  have h3 : (2 : ZMod N) * ((m + 1 : ℕ) : ZMod N) = 1 := by
    have : ((2 * m + 1 : ℕ) : ZMod N) = 0 := by rw [← hm]; exact ZMod.natCast_self N
    push_cast at this ⊢
    linear_combination this
  calc ∑ k : ZMod N, k = ((m + 1 : ℕ) : ZMod N) * ((2 : ZMod N) * ∑ k : ZMod N, k) := by
        rw [← mul_assoc, mul_comm ((m + 1 : ℕ) : ZMod N), h3, one_mul]
    _ = 0 := by rw [h2, mul_zero]

theorem sum_label_eq_zero_of_parameters [NeZero N] (hpar : Par N n u) : ∑ k : ZMod N, lab N n u k = 0 := by
  have h : ∀ k : ZMod N, lab N n u k = k - (if MemPowersMod N n u k then k else 0) := fun k => by
    unfold lab
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases h1 : MemPowersMod N n u k <;> simp [h0, h1]
  have himg : (Finset.univ.filter (MemPowersMod N n u)) = (Finset.range n).image (fun j => (u : ZMod N) ^ j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, MemPowersMod]
    exact ⟨fun ⟨j, hj, hk⟩ => ⟨j, hj, hk.symm⟩, fun ⟨j, hj, hk⟩ => ⟨j, hj, hk.symm⟩⟩
  have hinj : Set.InjOn (fun j => (u : ZMod N) ^ j) (Finset.range n : Set ℕ) := by
    have h4 := pow_injOn_Iio_orderOf (x := (u : ZMod N))
    rw [hpar.ord] at h4
    intro a ha b hb hab
    exact h4 (by simpa using ha) (by simpa using hb) hab
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_sub_distrib, sum_zmod hpar, ← Finset.sum_filter, himg,
    Finset.sum_image hinj, sum_u hpar, sub_zero]

abbrev ab (N n u : ℕ) (b : ZMod N) (i : Fin N) : ZMod N := lab N n u (i.val : ZMod N) + b

theorem ab_sum (hpar : Par N n u) (b : ZMod N) : ∑ i, ab N n u b i = 0 := by
  have hN : 0 < N := by have := hpar.three; omega
  haveI : NeZero N := ⟨hN.ne'⟩
  have hbij : Function.Bijective fun i : Fin N => ((i.val : ℕ) : ZMod N) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a c hac => ?_, by simp [ZMod.card]⟩
    have := congrArg ZMod.val hac
    simp only [ZMod.val_natCast] at this
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt c.2] at this)
  have h1 := hbij.sum_comp (fun k => lab N n u k)
  simp only [ab, Finset.sum_add_distrib, h1, sum_label_eq_zero_of_parameters hpar, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem ab_ne (hpar : Par N n u) {b : ZMod N} (hb : MemPowersMod N n u (-b)) (i : Fin N) : ab N n u b i ≠ 0 := by
  intro h
  obtain ⟨r, hr, hbr⟩ := hb
  have hun : IsUnit ((u : ZMod N) ^ r) := (u_unit hpar).pow r
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  have h1 : lab N n u (i.val : ZMod N) = (u : ZMod N) ^ r := by
    rw [← hbr]; exact eq_neg_of_add_eq_zero_left h
  unfold lab at h1
  split_ifs at h1 with hc
  · exact hun.ne_zero h1.symm
  · exact hc (Or.inr ⟨r, hr, h1⟩)

end
end DworkFamily.M.MonodromyTraceIdentity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.M.MonodromyTraceIdentity

theorem Dgl_mul_apply' {n : ℕ} {k : Type} [Field k] {g h : GL (Fin n) k} (hh : IsDiagonalGL h) (i l : Fin n) :
    (g * h).val i l = g.val i l * h.val l l := by
  show (g.val * h.val) i l = _
  rw [Matrix.mul_apply, Finset.sum_eq_single l (fun b _ hb => by rw [hh b l hb, mul_zero]) (by simp)]

theorem hom_conj {M : Type} [CommGroup M] {H : Subgroup G} {f : G → M}
    (h : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) {δ a : G} (hδ : δ ∈ H) (ha : a ∈ H) :
    f (δ * a * δ⁻¹) = f a := by
  have h1 : f 1 = 1 := by
    have := h 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have h2 : f δ * f δ⁻¹ = 1 := by rw [← h _ hδ _ (inv_mem hδ), mul_inv_cancel, h1]
  rw [h _ (mul_mem hδ ha) _ (inv_mem hδ), h _ hδ _ ha, mul_right_comm, h2, one_mul]

theorem c1_mul {A : Type} [CommRing A] {θ : G → Aˣ} {H : Subgroup G} (h : IsHom H (PolarisedDeformation.c1 θ)) :
    ∀ a ∈ H, ∀ b ∈ H, θ (a * b) = θ a * θ b := fun a ha b hb => by
  have h1 := congrArg (fun m : GL (Fin 1) A => m.val 0 0) (h a ha b hb)
  apply Units.ext
  have h2 : ∀ g, (PolarisedDeformation.c1 θ g).val 0 0 = (θ g : A) := fun g => by simp [PolarisedDeformation.c1, TensorProductLifting.dg]
  have h3 : (PolarisedDeformation.c1 θ a * PolarisedDeformation.c1 θ b).val 0 0 = (θ a : A) * (θ b : A) := by
    show ((PolarisedDeformation.c1 θ a).val * (PolarisedDeformation.c1 θ b).val) 0 0 = _
    rw [Matrix.mul_apply]
    simp [h2]
  simp only [h2, h3] at h1
  simpa using h1

theorem eps_conj {p : ℕ} [Fact p.Prime] (τ g : G) : eps p (τ⁻¹ * g * τ) = eps p g := by
  unfold eps
  have h : (τ⁻¹ * g * τ).toRingEquiv = (τ.toRingEquiv)⁻¹ * g.toRingEquiv * τ.toRingEquiv := rfl
  rw [h, map_mul, map_mul, map_inv, mul_comm _ (cyclotomicCharacter Qb p g.toRingEquiv),
    inv_mul_cancel_right]

section
variable {N n u : ℕ}

theorem tau_K0 (hpar : Par N n u) {τ : G} (hτ : ∀ z : Qb, z ^ N = 1 → τ z = z ^ u) : τ ∈ Gal (K0 N n u) := by
  have hN : 0 < N := by have := hpar.three; omega
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  have := (forall_mem_adjoin_smul_eq_self_iff ℚ
    (S := {y | ∃ z : Qb, z ^ N = 1 ∧ y = ∑ j ∈ Finset.range n, z ^ (u ^ j)}) τ).2 (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hy
      show τ _ = _
      rw [map_sum]
      have h1 : ∀ j ∈ Finset.range n, τ (z ^ (u ^ j)) = z ^ (u ^ (j + 1)) := fun j _ => by
        rw [map_pow, hτ z hz, ← pow_mul, ← pow_succ']
      rw [Finset.sum_congr rfl h1]
      have h2 := Finset.sum_range_succ (fun j => z ^ (u ^ j)) n
      have h3 := Finset.sum_range_succ' (fun j => z ^ (u ^ j)) n
      have h4 : z ^ (u ^ n) = z := by
        rw [← pow_val hN hz, Nat.cast_pow, u_pow_n hpar, ZMod.val_one, pow_one]
      rw [h4] at h2
      rw [h2] at h3
      simp only [pow_zero, pow_one] at h3
      exact (add_right_cancel h3).symm)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 this

theorem tau_pow {τ : G} (hτ : ∀ z : Qb, z ^ N = 1 → τ z = z ^ u) (i : ℕ) :
    ∀ z : Qb, z ^ N = 1 → (τ ^ i) z = z ^ (u ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    intro z hz
    rw [pow_succ]
    show (τ ^ i) (τ z) = _
    rw [hτ z hz, map_pow, ih z hz, ← pow_mul, ← pow_succ]

theorem sig_exists (hpar : Par N n u) : ∃ σ : Fin n → G, ∀ i, σ i ∈ Gal (K0 N n u) ∧
    ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val) ∧ ∀ z : Qb, z ^ N = 1 → σ i z = z ^ (u ^ i.val) := by
  have hN : 0 < N := by have := hpar.three; omega
  obtain ⟨τ, hτ⟩ := exists_tau hN (u_coprime hpar)
  refine ⟨fun i => τ ^ i.val, fun i => ⟨pow_mem (tau_K0 hpar hτ) _, fun z hz => ?_, tau_pow hτ _⟩⟩
  rw [← Nat.cast_pow, pow_val hN hz]
  exact tau_pow hτ _ z hz

theorem mem_conj (hN : 0 < N) (a : G) {g : G} (hg : g ∈ Gal (cyc N)) : a * g * a⁻¹ ∈ Gal (cyc N) :=
  mem_Gal_cyc fun z hz => by
    show a (g (a⁻¹ z)) = z
    rw [fix_root hg (by rw [← map_pow, hz, map_one])]
    exact a.apply_symm_apply z

theorem comm_mem (hN : 0 < N) (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ Gal (cyc N) :=
  mem_Gal_cyc fun z hz => by
    have h1 : (b⁻¹ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
    show a (b (a⁻¹ (b⁻¹ z))) = z
    rw [comm_root hN b a⁻¹ (z := b⁻¹ z) h1]
    have h2 : b (b⁻¹ z) = z := b.apply_symm_apply z
    rw [h2]
    exact a.apply_symm_apply z

theorem off_diag (hpar : Par N n u) {σ : Fin n → G} (hσ : ∀ i, ∀ z : Qb, z ^ N = 1 → σ i z = z ^ (u ^ i.val))
    {g : G} (hg : g ∈ Gal (cyc N)) {i k : Fin n} (hik : i ≠ k) : (σ i)⁻¹ * g * σ k ∉ Gal (cyc N) := by
  intro hx
  have hN : 0 < N := by have := hpar.three; omega
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 := fix_root hx hζ.pow_eq_one
  have h2 : (σ i)⁻¹ (g (σ k ζ)) = ζ := h1
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hσ i ζ hζ.pow_eq_one, hσ k ζ hζ.pow_eq_one,
    fix_root hg (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]), ← pow_val hN hζ.pow_eq_one,
    ← pow_val hN hζ.pow_eq_one (u ^ i.val)] at h2
  have h3 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2
  have h4 := ZMod.val_injective N h3
  rw [Nat.cast_pow, Nat.cast_pow] at h4
  have h5 := pow_injOn_Iio_orderOf (x := (u : ZMod N))
  rw [hpar.ord] at h5
  exact hik (Fin.ext (h5 (by simp) (by simp) h4)).symm
end

end DworkFamily.M.MonodromyTraceIdentity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.M.MonodromyTraceIdentity

section
variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J)

theorem Th_hom (hpar : Par N n u) (hp : ¬ p ∣ N) {e : ZMod N} (he : IsUnit e) (hv : ∀ z : Qb, z ^ N = 1 →
    (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val) (i : Fin n) :
    IsHom (Gal (cyc N)) (Th F i) := fun a ha b hb => by
  have h := F.v0mul a b 1 1 (Gal_le N n u ha) (Gal_le N n u hb) (one_pow _) (one_pow _)
  rw [map_one, mul_one] at h
  unfold Th
  rw [h, reductionGL_mul, diagonalEntryUnit_mul (Dgl_V F hpar hp he hv ha) (Dgl_V F hpar hp he hv hb)]

theorem smooth_diagonalCharAtZero (hpar : Par N n u) (i : Fin n) : Sm (Gal (cyc N)) (Th F i) := by
  have hN : 0 < N := by have := hpar.three; omega
  have hrep := F.rep (K0 N n u) 1 0 (fd_K0 hN n u) le_rfl (one_mem _) (zero_mem _) one_ne_zero
    (by rw [zero_pow hN.ne']; exact zero_ne_one)
  obtain ⟨M, fM, hM⟩ := PolarisedDeformation.th2.sm_red_of_isRep hrep
  refine ⟨M, fM, fun g hg hgM => ?_⟩
  have h1 := hM g (Gal_le N n u hg) hgM
  unfold Th
  have h2 : rd (F.V0 g 1) = 1 := by
    rw [F.v0R g (Gal_le N n u hg)]
    exact h1
  rw [h2, diagUnit_one]

theorem Th_key (hpar : Par N n u) (hp : ¬ p ∣ N) {e : ZMod N} (he : IsUnit e) (hv : ∀ z : Qb, z ^ N = 1 →
    (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val) (i : Fin n) :
    ∃ (T : G → (Ol p)ˣ) (τ : G), (∀ a ∈ Gal (cyc N), ∀ b ∈ Gal (cyc N), T (a * b) = T a * T b) ∧
      (∀ g ∈ Gal (cyc N), (Th F i g : kl p) = IsLocalRing.residue (Ol p) (T (τ⁻¹ * g * τ) : Ol p)) ∧
      ∀ x ∈ Gal (cyc N), ∀ c : G, PolarisedDeformation.GreenbergWilesCohomology.Conj c →
        ((T x : Ol p) : Ql p) * ((T (c * x * c⁻¹) : Ol p) : Ql p) * eps p x ^ (N - 2) = 1 := by
  have hN : 0 < N := by have := hpar.three; omega
  have hN2 : 2 ≤ N := by have := hpar.three; omega
  obtain ⟨θ, b, e', hb, -, hrep, hθ, hind⟩ := F.fer (K0 N n u) 1 (fd_K0 hN n u) le_rfl (one_mem _) one_ne_zero
  obtain ⟨σ, hσ⟩ := sig_exists hpar
  obtain ⟨W, hW, X, hX⟩ := hind σ (fun i => ⟨(hσ i).1, (hσ i).2.1⟩)
  have hsup : K0 N n u ⊔ cyc N = cyc N := sup_eq_right.2 (K0_le N n u)
  rw [hsup] at hrep hθ hW
  have hσr : ∀ i, ∀ z : Qb, z ^ N = 1 → σ i z = z ^ (u ^ i.val) := fun i => (hσ i).2.2
  have hWd : ∀ g ∈ Gal (cyc N), ∀ a c : Fin n, a ≠ c → (W g).val a c = 0 := fun g hg a c hac => by
    rw [hW g (Gal_le N n u hg) a c, if_neg (off_diag hpar hσr hg hac)]
  have hmc : ∀ g ∈ Gal (cyc N), ∀ τ : G, τ⁻¹ * g * τ ∈ Gal (cyc N) := fun g hg τ => by
    have := mem_conj (N := N) hN τ⁻¹ hg
    rwa [inv_inv] at this
  have hWa : ∀ g ∈ Gal (cyc N), ∀ a : Fin n, (W g).val a a = (θ ((σ a)⁻¹ * g * σ a) : Ol p) := fun g hg a => by
    rw [hW g (Gal_le N n u hg) a a, if_pos (hmc g hg _)]
  have hWD : ∀ g ∈ Gal (cyc N), IsDiagonalGL (rd (W g)) := fun g hg a c hac => by
    show IsLocalRing.residue (Ol p) ((W g).val a c) = 0
    rw [hWd g hg a c hac, map_zero]
  obtain ⟨k, hk⟩ : ∃ k, (rd X).val i k ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 : (rd X * (rd X)⁻¹).val i i = 1 := by rw [mul_inv_cancel]; simp
    have h2 : ((rd X).val * ((rd X)⁻¹).val) i i = 1 := h1
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun c _ => by rw [hcon c, zero_mul])] at h2
    exact zero_ne_one h2
  obtain ⟨e₀, he₀, hv₀⟩ := F.v0z
  have ha : ∀ q, ab N n u b q ≠ 0 := ab_ne hpar hb
  have hsum := ab_sum hpar b
  have hjrep := J.rep N N (ab N n u b) hN hp hN2 ha hsum
  have hT := c1_mul hjrep.1
  refine ⟨J.th N N (ab N n u b), σ k, hT, fun g hg => ?_, fun x hx c hc => ?_⟩
  · have hx := hmc g hg (σ k)
    have h1 : ((θ ((σ k)⁻¹ * g * σ k) : Ol p) : Ql p) = ((J.th N N (ab N n u b) ((σ k)⁻¹ * g * σ k) : Ol p) : Ql p) := by
      have := hθ 1 (one_pow _) _ hx
      rw [map_one, div_one, map_one, one_pow, mul_one] at this
      exact this
    have h2 : (θ ((σ k)⁻¹ * g * σ k) : Ol p) = (J.th N N (ab N n u b) ((σ k)⁻¹ * g * σ k) : Ol p) := Subtype.ext h1
    rw [← h2, ← hWa g hg k]
    have h3 : rd (F.V0 g 1) * rd X = rd X * rd (W g) := by
      rw [F.v0R g (Gal_le N n u hg)]
      have := hX g (Gal_le N n u hg)
      show rd (F.R 1 0 g) * _ = _
      rw [this, reductionGL_mul, reductionGL_mul, show rd X⁻¹ = (rd X)⁻¹ from map_inv _ _]
      group
    have h4 : (rd (F.V0 g 1) * rd X).val i k = (rd X * rd (W g)).val i k := by rw [h3]
    rw [Dgl_mul_apply (Dgl_V F hpar (hp) he hv hg), Dgl_mul_apply' (hWD g hg)] at h4
    have h5 : (Th F i g : kl p) = (rd (F.V0 g 1)).val i i := coe_diagonalEntryUnit (Dgl_V F hpar hp he hv hg) i
    rw [h5]
    have h4' : (rd X).val i k * (rd (F.V0 g 1)).val i i = (rd X).val i k * (rd (W g)).val k k := by
      rw [mul_comm]; exact h4
    exact mul_left_cancel₀ hk h4'
  · have h1 := J.dual N N (ab N n u b) hN hp hN2 ha hsum x hx
    have h2 := J.conj N N (ab N n u b) hN hp hN2 ha hsum c hc x hx
    rw [h2] at h1
    exact h1

theorem Th_weight (hpar : Par N n u) (hp : ¬ p ∣ N) {e : ZMod N} (he : IsUnit e) (hv : ∀ z : Qb, z ^ N = 1 →
    (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val) (i : Fin n)
    (c : G) (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) (g : G) (hg : g ∈ Gal (cyc N)) :
    ((Th F i g * Th F i (c * g * c⁻¹) : (kl p)ˣ) : kl p) * om p g ^ (N - 2) = 1 := by
  have hN : 0 < N := by have := hpar.three; omega
  have hN3 : 0 < N - 2 := by have := hpar.three; omega
  obtain ⟨T, τ, hT, hres, hw⟩ := Th_key F hpar hp he hv i
  have hmc : ∀ g ∈ Gal (cyc N), ∀ τ : G, τ⁻¹ * g * τ ∈ Gal (cyc N) := fun g hg τ => by
    have := mem_conj (N := N) hN τ⁻¹ hg
    rwa [inv_inv] at this
  have hcg := mem_conj (N := N) hN c hg
  have hx := hmc g hg τ
  have hA := hmc _ hcg τ
  obtain ⟨x, hxd⟩ : ∃ x, x = τ⁻¹ * g * τ := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A, A = τ⁻¹ * (c * g * c⁻¹) * τ := ⟨_, rfl⟩
  rw [← hxd] at hx
  rw [← hAd] at hA
  have hδ : c * τ⁻¹ * c⁻¹ * τ ∈ Gal (cyc N) := by
    have := comm_mem (N := N) hN c τ⁻¹
    rwa [inv_inv] at this
  have hB : T (c * x * c⁻¹) = T A := by
    have h1 : c * x * c⁻¹ = (c * τ⁻¹ * c⁻¹ * τ) * A * (c * τ⁻¹ * c⁻¹ * τ)⁻¹ := by
      rw [hxd, hAd]; group
    rw [h1]
    exact hom_conj hT hδ hA
  have h1 := hw x hx c hc
  rw [hB, hxd, eps_conj, ← hxd] at h1
  have hE : (Ol p).valuation (eps p g) = 1 := by
    refine val_root (Ol p) hN3 rfl ?_
    have h2 := congrArg (Ol p).valuation h1
    rw [map_mul, map_mul, ValuationSubring.valuation_unit, ValuationSubring.valuation_unit, one_mul, one_mul,
      map_one] at h2
    exact h2
  have hEO : eps p g ∈ Ol p := ((Ol p).valuation_le_one_iff _).1 hE.le
  have hr := congrArg (rs p) h1
  rw [residueMap_mul₂ (mul_mem (T x : Ol p).2 (T A : Ol p).2) (pow_mem hEO _), residueMap_mul₂ (T x : Ol p).2 (T A : Ol p).2,
    residueMap_pow₂ hEO, residueMap_one₂, residueMap_coe, residueMap_coe] at hr
  rw [Units.val_mul, hres g hg, hres _ hcg, ← hxd, ← hAd]
  exact hr
end

end DworkFamily.M.MonodromyTraceIdentity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.M

namespace MonodromyTraceIdentity

theorem pow_val' {M : Type} [Monoid M] {m : ℕ} [NeZero m] {x : M} (hx : x ^ m = 1) (a : ℕ) :
    x ^ ((a : ZMod m)).val = x ^ a := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod a hx]

theorem coe_rootReductionUnit_inv_pow {p : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) {m : ℕ} (hm : 0 < m) {w : Qb} (hw : w ^ m = 1) (k : ℕ) :
    ((iu j w⁻¹ ^ k : (kl p)ˣ) : kl p) = io j w ^ ((-(k : ZMod m)).val) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have hx : io j w ^ m = 1 := by rw [← rootReduction_pow j hm hw, hw, rootReduction_one]
  have hw0 : w ≠ 0 := fun h => by
    rw [h, zero_pow hm.ne'] at hw; exact zero_ne_one hw
  have hinv : w⁻¹ = w ^ (m - 1) := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_succ, Nat.sub_add_cancel hm, hw]
  have hiw : (w⁻¹) ^ m = 1 := by rw [inv_pow, hw, inv_one]
  have hcast : -(k : ZMod m) = (((m - 1) * k : ℕ) : ZMod m) := by
    rw [Nat.cast_mul, Nat.cast_sub hm, ZMod.natCast_self]
    simp
  rw [Units.val_pow_eq_pow_val, coe_rootReductionUnit j hm hiw, hinv, rootReduction_pow j hm hw, ← pow_mul, hcast, pow_val' hx]

theorem trace_red {n p : ℕ} [Fact p.Prime] (ρ : GL (Fin n) (Ol p)) :
    rs p (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) ρ).val.trace =
      (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) ρ).val.trace := by
  have h1 : (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) ρ).val.trace = ((ρ.val.trace : Ol p) : Ql p) := by
    simp only [Matrix.trace]
    exact (map_sum (algebraMap (Ol p) (Ql p)) _ _).symm
  have h2 : (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) ρ).val.trace =
      IsLocalRing.residue (Ol p) ρ.val.trace := by
    simp only [Matrix.trace]
    exact (map_sum (IsLocalRing.residue (Ol p)) _ _).symm
  rw [h1, h2, residueMap_coe]

end MonodromyTraceIdentity

open MonodromyTraceIdentity in
theorem traceIdentity_of_kummerCoversOfLine (kum : KummerCoversOfLine) : TrId := by
  intro N n u p _ j J F p0 X0 hpar hp _ hat hgeo
  have c : Ctx F p0 X0 := ⟨hpar, hp, hat, hgeo⟩
  have hN0 := c.N0
  have hodd := hpar.odd
  have h2N : 0 < 2 * N := by omega
  haveI : NeZero N := ⟨hN0.ne'⟩
  haveI : NeZero (2 * N) := ⟨h2N.ne'⟩
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  obtain ⟨e, he, hv⟩ := F.v0z
  obtain ⟨y, hy, hy0, hyO, hπ⟩ := exists_y p0 hN0
  obtain ⟨b, hb⟩ := Lc_all c kum hy hy0 hyO hπ hv he
  refine ⟨Th F, fun i => -(e * (u : ZMod N) ^ i.val), fun i => -((b i : ℕ) : ZMod (2 * N)),
    {2, p} ∪ N.primeFactors, fun i => ⟨Th_hom F hpar c.pN he hv i, smooth_diagonalCharAtZero F hpar i, ?_, ?_⟩, ?_⟩
  · exact neg_ne_zero.2 (he.mul ((u_unit hpar).pow _)).ne_zero
  · exact fun c' hc' g hg => Th_weight F hpar c.pN he hv i c' hc' g hg
  intro P φ hP hOff hQ hF s hs hs1
  have h2 : ((2 : ℕ) : Zb) ∉ P := hOff 2 (by simp) Nat.prime_two
  have hpP : (p : Zb) ∉ P := hOff p (by simp) Fact.out
  have hNP : (N : Zb) ∉ P := off_nat hP hN0 fun q hq hd =>
    hOff q (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq, hd, hN0.ne'⟩)) hq
  obtain ⟨c₀, t₀, ht0, hinv, hne, hmk, hcP, h1P, hzN, hzchr, hyc⟩ := spec_data hodd hP hF hQ h2 hNP hs hs1
  have hσ : φ⁻¹ ∈ Gal (cyc N) := inv_mem hF.1
  obtain ⟨z, hzd⟩ : ∃ z, z = φ⁻¹ t₀ / t₀ := ⟨_, rfl⟩
  rw [← hzd] at hzN hzchr
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_pow hN0.ne'] at hzN; exact zero_ne_one hzN
  obtain ⟨p1⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 t₀
  obtain ⟨g, ho, ht, hd, hπ1⟩ := exists_decomposition_elt_scaling p1 φ⁻¹ z hz0 (by rw [hzd]; field_simp)
  have hg : IsOverCyclotomicGalois N g := ⟨φ⁻¹, hσ, ho, z, hzN, ht⟩
  obtain ⟨X, hX⟩ := F.spec t₀ p1 ht0 hne
  have hX1 := hX g φ⁻¹ (Gm_G0 hpar hg) hd
  rw [hinv] at hX1
  have hyv : p1.O.valuation y = 1 := by
    refine val_root _ h2N hy ?_
    rw [one_sub_alg]
    refine val_pol p1 _ ?_
    simp only [eval_sub, eval_one, eval_pow, eval_X]
    exact sub_ne_zero.2 (Ne.symm hne)
  have hyO1 : y ∈ p1.O := (p1.O.valuation_le_one_iff _).1 hyv.le
  have hy1 : p1.π y ^ (2 * N) = 1 - t₀ ^ N := by
    rw [← pi_pow p1 hyO1, hy, one_sub_alg, (p1.pol _).2]
    simp
  obtain ⟨hc'1, hgy⟩ := kummerCocycle_spec₂ hN0 hy hy0 hg
  have hσy : φ⁻¹ (p1.π y) = ky y g * p1.π y := by
    rw [← hπ1 y hyO1, hgy, pi_mul p1 (constEmbed_mem_valuationRing p1 _) hyO1, residue_constEmbed]
  have hcchr := hyc _ _ hy1 hσy
  have hL := fun i => hb i g φ⁻¹ z (ky y g) hσ ho hzN ht hgy
  have hNdvd : GaloisComparison.qq (cyc N) P ≡ 1 [MOD N] :=
    ((Nat.modEq_iff_dvd' hQ.one_le).2 ((Dvd.intro_left 2 rfl).trans (Q_mod hodd hP hF hQ h2 hNP))).symm
  have hfr := F.frob (cyc N) (c₀ : Qb) 1 P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 φ 1 (MonodromyTraceIdentity.fd_cyc hN0) (K0_le N n u)
    (_root_.natCast_mem _ _) (one_mem _) hP hpP hNP ⟨(c₀ : Zb), 1, algebraicInteger_coe_natCast c₀, algebraicInteger_coe_one, hcP, h1P, hmk, map_one _⟩ hF
    one_pos (by rwa [pow_one])
  rw [pow_one, pow_one] at hfr
  have hlhs : rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
      (F.rhob g).val.trace := by
    rw [map_mul, map_pow, map_neg, map_one, ← hfr]
    show rs p (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) _).val.trace = _
    rw [trace_red, hX1]
    show _ = (X.val * (red (F.R (c₀ : Qb) 1) φ⁻¹).val * (X⁻¹).val).trace
    exact (Matrix.trace_units_conj X _).symm
  rw [hlhs]
  have hsum : (F.rhob g).val.trace = ∑ i, (Lc F X0 i g : kl p) := by
    have h1 : (F.rhob g).val.trace = (X0⁻¹ * F.rhob g * X0).val.trace :=
      (Matrix.trace_units_conj' X0 _).symm
    rw [h1, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => (coe_diagonalEntryUnit (Dgl_gm c hg) i).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc1 : chr N P (GaloisComparison.qq (cyc N) P) s ^ N = 1 := by rw [← hzchr, inv_pow, hzN, inv_one]
  have hc2 : chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s) ^ (2 * N) = 1 := by
    rw [← hcchr, inv_pow, hc'1, inv_one]
  have h1 : ((iu j z ^ (e * (u : ZMod N) ^ i.val).val : (kl p)ˣ) : kl p) =
      io j (chr N P (GaloisComparison.qq (cyc N) P) s) ^ (-(e * (u : ZMod N) ^ i.val)).val := by
    have := coe_rootReductionUnit_inv_pow j hN0 hc1 (e * (u : ZMod N) ^ i.val).val
    have hz' : (chr N P (GaloisComparison.qq (cyc N) P) s)⁻¹ = z := by rw [← hzchr, inv_inv]
    rwa [ZMod.natCast_zmod_val, hz'] at this
  have h2 : ((iu j (ky y g) ^ b i : (kl p)ˣ) : kl p) =
      io j (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s)) ^ (-((b i : ℕ) : ZMod (2 * N))).val := by
    have := coe_rootReductionUnit_inv_pow j h2N hc2 (b i)
    have hz' : (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s))⁻¹ = ky y g := by rw [← hcchr, inv_inv]
    rwa [hz'] at this
  rw [hL i, Units.val_mul, Units.val_mul, h1, h2]

end DworkFamily.M
end
end
