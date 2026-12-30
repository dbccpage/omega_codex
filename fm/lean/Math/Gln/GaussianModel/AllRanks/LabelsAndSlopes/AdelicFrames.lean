import Gln.GaussianModel.AllRanks.Chart.Sharp

namespace Grand.Label

open Filter Topology Set Tube 𝔸
open Matrix hiding vec

variable {n m M : ℕ} [NeZero M] {N : Window} {H : AddSubgroup (Fin n → 𝔸)} {q : ℚ} {v : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℝ} {c : Chain n} {t τ : ℝ}
  {U : Chart n N}

def reals (H : AddSubgroup (Fin n → 𝔸)) (q : ℚ) : AddSubgroup (Fin n → ℝ) where
  carrier := {v | ∃ y ∈ lattice (Fin n) q, vec (WithLp.toLp 2 v) y ∈ H}
  zero_mem' := ⟨0, zero_mem _, H.zero_mem⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, H.add_mem b d⟩
  neg_mem' := fun ⟨_, a, b⟩ => ⟨_, neg_mem a, H.neg_mem b⟩

theorem mem_reals_den : v ∈ reals H (N.den : ℚ)⁻¹ ↔ ∃ a, (WithLp.toLp 2 v, a) ∈ N.image H :=
  ⟨fun ⟨y, a, b⟩ => (Window.exists_inCell.2 a).imp fun _ a => ⟨y, a, b⟩, fun ⟨_, y, a, b⟩ => ⟨y, a.mem, b⟩⟩

theorem mem_reals_mod : v ∈ reals H N.mod ↔ (WithLp.toLp 2 v, 0) ∈ N.image H := exists_congr fun _ => and_congr_left' Window.inCell_zero.symm

theorem smul_vec (q : ℚ) (v : Fin n → ℝ) (y) : q • vec (WithLp.toLp 2 v) y = vec (WithLp.toLp 2 ((q : ℝ) • v)) (q • y) := by
  ext <;> simp [Rat.smul_def]

theorem mem_reals_enter (h : U.IsSharp c) : v ∈ reals (c.group N.mod (U.enter c)) (N.den : ℚ)⁻¹ ↔ ∃ t, (N.den : ℝ)⁻¹ • U.g c *ᵥ pt t = v := by
  rw [mem_reals_den, ← Chain.atoms, (h.mem_Ico_iff.1 ⟨le_rfl, h.enter_lt⟩).2]
  exact ⟨fun ⟨_, p, _, e⟩ => ⟨p.1, congr($(e).1.ofLp)⟩, fun ⟨t, e⟩ =>
    ⟨U.datum.cell *ᵥ fun i => t i, (t, U.datum.cell *ᵥ fun i => t i), U.datum.mem_atoms.2 (by simp), by rw [← e]; rfl⟩⟩

theorem saturated (s : c.z = 0) (ht : t ∈ c.times M) (l : τ ≤ t) (leg : ¬c.leg ∣ m) (z : q ≠ 0) (a : v ∈ reals (c.group M t) q)
    (b : m • v ∈ reals (c.group M τ) q) : v ∈ reals (c.group M τ) q := by
  obtain ⟨x, hx, a⟩ := a
  obtain ⟨y, hy, b⟩ := b
  have m0 : m ≠ 0 := fun e => leg (e ▸ dvd_zero _)
  replace b := c.inv_smul_mem_group M s leg b
  rw [smul_vec, ← Nat.cast_smul_eq_nsmul ℝ, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (by simpa)] at b
  have loc : Chain.IsLocal c.leg ((m : ℚ)⁻¹ • y - x) := c.isLocal_of_mem_group M s ht (sub_mem (c.group_mono M l b) a) (by simp)
  obtain ⟨k, hk⟩ := (Tendsto.eventually loc ((isOpen_lattice z).mem_nhds (zero_mem _))).exists
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 ((c.leg_prime.coprime_iff_not_dvd.2 leg).pow_left k)
  have hm : m • ((m : ℚ)⁻¹ • y - x) ∈ lattice (Fin n) q := by
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by simpa)]; exact sub_mem hy (nsmul_mem hx m)
  have := add_mem (zsmul_mem (show _ ∈ lattice (Fin n) q from hk) u) (zsmul_mem hm w)
  rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e, one_smul] at this
  exact ⟨_, by simpa using add_mem this hx, b⟩

noncomputable def address (g : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) Zhat) : (Fin n → ℤ) →+ Fin n → 𝔸 :=
  .mk' (fun t => vec (WithLp.toLp 2 (g *ᵥ pt t)) fun i => ((L *ᵥ fun j => (t j : Zhat)) i).1) fun s t => by
    ext <;> simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem address_apply (g : Matrix (Fin n) (Fin n) ℝ) (L t) : address g L t = vec (WithLp.toLp 2 (g *ᵥ pt t)) fun i => ((L *ᵥ fun j => (t j : Zhat)) i).1 := rfl

theorem exists_address (h : U.IsSharp c) : ∃ L, (∀ t, (N.den : ℚ)⁻¹ • address (U.g c) L t ∈ c.group N.mod (U.enter c)) ∧
    ∀ (m : ℕ) [NeZero m], (∀ x ∈ c.group N.mod (U.enter c), (m : ℚ)⁻¹ • x ∈ c.group N.mod (U.enter c)) → IsUnit (L.map (Window.int m).residue) := by
  choose y hy mem using fun j => (mem_reals_enter h).2 ⟨Pi.single j 1, rfl⟩
  choose L hL e using fun i j => mem_multiples.1 (mem_lattice.1 (hy j) i)
  have key (t) : (N.den : ℚ)⁻¹ • address (U.g c) (of fun i j => ⟨L i j, hL i j⟩) t ∈ c.group N.mod (U.enter c) := by
    rw [pi_eq_sum_univ' t, map_sum, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [map_zsmul, smul_comm, address_apply, smul_vec, Rat.cast_inv, Rat.cast_natCast]
    convert zsmul_mem (mem j) (t j)
    ext i
    simpa [mulVec, dotProduct, Pi.single_apply, -AddSubmonoidClass.coe_finsetSum] using e i j
  generalize (of fun i j => (⟨L i j, hL i j⟩ : Zhat)) = L at key
  refine ⟨L, key, fun m _ div => mulVec_surjective_iff_isUnit.1 (Finite.surjective_of_injective ((injective_iff_map_eq_zero (mulVecLin _)).2 fun a z => ?_))⟩
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective.comp_left a
  have x := div _ (key t)
  rw [smul_comm, address_apply, smul_vec, smul_vec] at x
  obtain ⟨s, e⟩ := (mem_reals_enter h).1 ⟨_, mem_lattice.2 fun i => mem_multiples.2 ⟨_, (mem_multiples_iff (NeZero.ne (m : ℚ))).1 <|
    (Window.int m).residue_eq_zero.1 ((RingHom.map_mulVec ..).trans (by simpa [Function.comp_def] using congrFun z i)), rfl⟩, x⟩
  simp only [Rat.cast_inv, Rat.cast_natCast] at e
  rw [smul_right_inj (inv_ne_zero (NeZero.ne _)), eq_inv_smul_iff₀ (NeZero.ne _), ← mulVec_smul] at e
  refine funext fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 ⟨s i, ?_⟩
  exact_mod_cast (show (t i : ℝ) = m * s i from (congrFun (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h.det_ne_zero.isUnit) e) i).symm)

theorem exists_divide (h : U.IsSharp c) (l : U.enter c ≤ τ) (leg : ¬c.leg ∣ m) (mem : v ∈ reals (c.group N.mod τ) N.mod) :
    ∃ t, (m : ℝ)⁻¹ • (v - (N.mod : ℝ) • U.g c *ᵥ pt t) ∈ reals (c.group N.mod τ) N.mod := by
  have : NeZero m := ⟨fun e => leg (e ▸ dvd_zero _)⟩
  obtain ⟨L, key, unit⟩ := exists_address h
  obtain ⟨y, hy, mem⟩ := mem
  choose w hw e using fun i => mem_multiples.1 (mem_lattice.1 hy i)
  obtain ⟨t, ht⟩ := (mulVec_surjective_iff_isUnit.2 (unit m fun _ => c.inv_smul_mem_group _ h.z_eq leg)).comp ZMod.intCast_surjective.comp_left
    fun i => (Window.int m).residue ⟨w i, hw i⟩
  have x := c.inv_smul_mem_group _ h.z_eq leg (sub_mem mem (c.group_mono _ l (nsmul_mem (key t) N.size)))
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm, N.inv_mul_size, address_apply, smul_vec, ← vec_sub, ← WithLp.toLp_sub, smul_vec] at x
  simp only [Rat.cast_inv, Rat.cast_natCast] at x
  refine ⟨t, _, mem_lattice.2 fun i => mem_multiples.2 ⟨_, (mem_multiples_iff (NeZero.ne (m : ℚ))).1 <|
    (Window.int m).residue_eq_zero (y := ⟨w i, hw i⟩ - (L *ᵥ fun j => (t j : Zhat)) i) |>.1 ?_, ?_⟩, x⟩
  · rw [map_sub, RingHom.map_mulVec, ← congrFun ht i]; simp [Function.comp_def]
  · rw [smul_comm, AddSubgroupClass.coe_sub, smul_sub, e]; rfl

theorem isUnit_of_residue {x : Zhat} (h : ∀ (m : ℕ) [NeZero m], IsUnit ((Window.int m).residue x)) : IsUnit x := by
  have : CompactSpace Zhat := isCompact_iff_compactSpace.1 isCompact_Zhat
  obtain ⟨y, e⟩ : 0 ∈ range fun y : Zhat => (x * y - 1).1 := (isCompact_range (by fun_prop)).isClosed.closure_subset <|
    (mem_closure_iff_nhds_basis hasBasis_multiples).2 fun m z => by
      have : NeZero m := ⟨z⟩
      obtain ⟨y, e⟩ := (ZMod.ringHom_surjective (Window.int m).residue).exists.1 (h m).exists_right_inv
      exact ⟨_, ⟨y, rfl⟩, (Window.int m).residue_eq_zero.1 (by rw [map_sub, map_mul, e, map_one, sub_self])⟩
  exact .of_mul_eq_one y (sub_eq_zero.1 (Subtype.ext e))

end Grand.Label
