import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LatticeShear
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangFrameLimit

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset Function Far 𝔸 Matrix Mirror
noncomputable section

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n N : ℕ} {p : Nat.Primes} {I J : Type} {l η : ℝ} {g : GL (Fin n) 𝔸} {α β : Fin n → ℤ} {x : Fin n → ℚ}

namespace Mirror

theorem tendsto_prime : Tendsto (fun p : Nat.Primes => (p : ℝ)) cofinite atTop :=
  tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite)

theorem eventually_unit {a : ℤ} (z : a ≠ 0) : ∀ᶠ p : Nat.Primes in cofinite, (a : ZMod p) ≠ 0 :=
  (tendsto_prime.eventually_gt_atTop a.natAbs).mono fun _ h e => natCast_ne_zero (by simpa) h
    ((ZMod.natCast_eq_zero_iff ..).2 (Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 e)))

def IsLow (p : Nat.Primes) (x : Fin n → ℚ) : Prop := ∃ N : ℕ, (N : ZMod p) ≠ 0 ∧ ratToFinite x ∈ lattice _ (N : ℚ)⁻¹

theorem eventually_isLow (x : Fin n → ℚ) : ∀ᶠ p in cofinite, IsLow p x :=
  let ⟨N, z, m⟩ := (divisible_ne_zero.and (eventually_mem_lattice (ratToFinite x))).exists
  (eventually_unit (Nat.cast_ne_zero.2 z)).mono fun _ h => ⟨N, by simpa using h, m⟩

theorem eventually_isLow_of_compact {K} (k : IsCompact K) : ∀ᶠ p in cofinite, ∀ g x, finiteGL g ∈ integralGL (Fin n) → address g x ∈ K → IsLow p x :=
  let ⟨N, z, m⟩ := (divisible_ne_zero.and (eventually_subset_lattice (k.image continuous_finite))).exists
  (eventually_unit (Nat.cast_ne_zero.2 z)).mono fun _ h _ _ i a => ⟨N, by simpa using h, (address_mem_lattice i).1 (m _ ⟨_, a, rfl⟩)⟩

theorem IsLow.res_add : IsLow p x → res p (α + β) x = res p α x + res p β x
  | ⟨_, u, m⟩ => Eq.trans (congrArg Rat.cast (by simp [dotProduct, add_mul, sum_add_distrib]))
    (((hasResidue_of_lattice α u m).add (hasResidue_of_lattice β u m)).cast_eq u)

theorem IsLow.res_smul (h : IsLow p x) (a : ℤ) : res p (a • α) x = a * res p α x :=
  (map_zsmul (AddMonoidHom.mk' (res p · x) fun _ _ => h.res_add) a α).trans (zsmul_eq_mul ..)

theorem res_int (z : Fin n → ℤ) : res p α (z ·) = (α ⬝ᵥ z : ℤ) := by rw [res, cast_dot, Rat.cast_intCast]

def orders (t : FarTest L n) (g : GL (Fin n) 𝔸) (s : t.Slots) (x : Fin n → ℚ) : ℝ := (t.label s).1 (address g x) / (t.kind (t.frame s) * density g)

end Mirror

namespace Residue
variable (𝕜 : Residue W p) (t : FarTest L n) {S : Finset I} {a b : I → ZMod p} {ψ φ : t.Slots → I → ℝ}

theorem has_res (α) : IsLow p x → 𝕜.Has ((α · : _ → ℚ) ⬝ᵥ x : ℚ) (res p α x)
  | ⟨N, u, m⟩ => by
    obtain ⟨a, e, k⟩ := hasResidue_of_lattice α u m
    have one : ‖𝕜.num (N : ℤ)‖ = 1 := (𝕜.norm_intCast _).trans ((Padic.norm_int_le_one _).antisymm (not_lt.1 (by
      rw [Padic.norm_intCast_lt_one_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa)))
    have := (𝕜.norm_intCast (N * (res p α x).val - a)).trans_lt (Padic.norm_intCast_lt_one_iff.2 (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [k]))
    rw [Has, ← one_mul ‖_‖]
    convert this using 1
    rw [← one, ← norm_mul, ← map_mul, Int.cast_sub, ← Rat.cast_intCast a, ← e]
    simp only [Rat.cast_mul, Int.cast_mul, Int.cast_natCast, Rat.cast_natCast, mul_sub]

def countOn (l : ℝ) (S : Finset I) (a : I → ZMod p) (ψ : t.Slots → I → ℝ) : ℝ := solCount t.frame (𝕜.neutral t.coeff) fun s =>
  (𝕜.frames.frame (t.kind (t.frame s) * l)).model ((t.label s).2 / t.kind (t.frame s)) S (fun x => (a x).val) (ψ s)

theorem value_eq_countOn {S} (h : ∀ s, vectors g (t.label s).1 ⊆ S) (α l) :
    t.value 𝕜.neutral (𝕜.farModel g α l) = 𝕜.countOn t (l * density g) S (res p α) (orders t g) :=
  congrArg _ (funext fun s => 𝕜.farModel_eq g α l _ (h s))

theorem countOn_map (f : J ↪ I) (S) : 𝕜.countOn t l (.map f S) a ψ = 𝕜.countOn t l S (fun x => a (f x)) fun s x => ψ s (f x) := by
  simp only [countOn, Acts.model_finsetMap]

theorem countOn_congr (z : 0 < l) {u} (ne : u ≠ 0) (h : ∀ x ∈ S, b x = u * a x) : 𝕜.countOn t l S b ψ = 𝕜.countOn t l S a ψ := by
  have (w : Pos) : Alike (fun s => (𝕜.frames.frame (w * l)).model ((t.label s).2 / w) S (fun x => (a x).val) (ψ s))
      fun s => (𝕜.frames.frame (w * l)).model ((t.label s).2 / w) S (fun x => (b x).val) (ψ s) := by
    have pos := (mul_pos w.2 z).trans_eq (𝕜.frames.scale_width (mul_pos w.2 z)).symm
    obtain ⟨f, i, -, e⟩ := (𝕜.frames.frame (w * l)).exists_affine pos ne 0
    convert Alike.image i _ using 2 with s
    rw [Ordinary.Frame.model_eq_residueOrderPolys _ pos (a := a) (by simp [Has]), Ordinary.Frame.model_eq_residueOrderPolys _ pos (a := b) (by simp [Has]), e]
    exact congrArg _ (funext fun j => sum_congr (filter_congr fun x m => by simp [h x m, ne]) fun _ _ => rfl)
  exact SameCounts.of_alike 𝕜.neutral this ⟨⟨t.Slots, t.Frames, t.frame, t.kind, id⟩, t.coeff⟩

theorem countOn_le (h : ∀ s, ∑ x ∈ S, |ψ s x - φ s x| ≤ η) : 𝕜.countOn t l S a ψ ≤ 𝕜.countOn t l S a φ + η * t.weight := by
  rw [RankTest.weight, ← weightOf_map 𝕜.neutral.toEmb]
  exact solCount_le_of_below _ _ fun _ => .of_dist fun s => (Acts.dist_model_le _ (fun _ _ => .nat _) ..).trans (by simpa using h s)

end Residue
end
end Grand
