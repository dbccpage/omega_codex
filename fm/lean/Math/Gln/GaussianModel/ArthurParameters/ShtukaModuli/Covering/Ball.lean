import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Covering.ChamberDistance
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.IsomorphismsAndDivisors

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}

theorem close_pair (u u') (m m' : Gal R) (i j) : Close G 𝔊 (G.stride * (i + j))
    ((G.chain (𝔊.disc R) u (teich 𝔊 m) i)⁻¹ * G.chain (𝔊.disc R) u' (teich 𝔊 m') j) ((G.chamber u m i)⁻¹ * G.chamber u' m' j) :=
  mul_add G.stride i j ▸ (close_chamber m i).inv.mul (close_chamber m' j)

theorem Ball.moves_iff {b b' : Ball 𝔖} (e : b.γ = b'.γ) {m m' : Gal 𝔊.k} (h : Over G 𝔊 b.u w m) (h' : Over G 𝔊 b'.u w m') {δ} (mem : δ ∈ 𝔖.Γ) :
    (b.path h).Moves δ (b'.path h') ↔
      δ = 1 ∧ ∀ j ≤ w.length, (G.chamber (b.u ++ w) m (b.u.length + j))⁻¹ * G.chamber (b'.u ++ w) m' (b'.u.length + j) ∈ G.I (loop 𝔊.k) := by
  refine (and_iff_right_of_imp fun p => 𝔖.deep δ mem _ b.mem ?_).symm.trans (and_congr_right fun one => forall₂_congr fun j l => ?_)
  · simpa [e, mul_assoc] using (((b'.within (m'.map (frob 𝔊)) w.length.zero_le).mul (within_of_mem (p 0 w.length.zero_le)).inv).mul
      (b.within (m.map (frob 𝔊)) w.length.zero_le).inv).mono (c' := 100 * (G.stride * 𝔖.radius)) (by omega)
  rw [← (close_pair ..).σ_mem_iff (𝔖.lt (by have := b.le; have := b'.le; have := 𝔖.roomy; omega))]
  simp [one, Ball.ch, e, σ_chain, mul_assoc]

section
variable {Ω : Type} [Field Ω] [Algebra 𝔊.k Ω] [PerfectRing Ω 𝔊.p] [IsAlgClosed Ω]

theorem exists_teich (u) (μ : Gal (𝔊.Δ Ω)) :
    ∃ m, ∀ j ≤ u.length, (G.chain (𝔊.disc Ω) u (teich 𝔊 m) j)⁻¹ * G.chain (𝔊.disc Ω) u μ j ∈ G.I (𝔊.disc Ω) := by
  simpa using! G.exists_steps (𝔊.disc Ω) u (fun c => teich 𝔊 (fun _ => c) 0) (fun m => ⟨m.map Δ.res, (Δ.dvd_iff _).2 (by simp [mul_comm])⟩) μ 1 (one_mem _)

theorem Ball.exists_gallery (b : Ball 𝔖) (z : Path Ω 𝔖) {μ} (p : (𝔊.const _ b.γ * G.chain (𝔊.disc Ω) b.u μ b.u.length)⁻¹ * z.ch 0 ∈ G.I (𝔊.disc Ω)) :
    ∃ m, Over G 𝔊 b.u w m ∧ ∀ j ≤ w.length, (b.ch (m.map (frob 𝔊)) j)⁻¹ * z.ch j ∈ G.I (𝔊.disc Ω) := by
  obtain ⟨ν, q⟩ := G.exists_steps (𝔊.disc Ω) w id (fun m => ⟨m, by simp [mul_comm]⟩) z.μ _ p
  obtain ⟨m, r⟩ := exists_teich (G := G) (b.u ++ w) fun j => if j < b.u.length then μ j else ν (j - b.u.length)
  obtain ⟨m, rfl⟩ : ∃ a : Gal Ω, a.map (frob 𝔊) = m :=
    let e := RingEquiv.ofBijective (frob (R := Ω) 𝔊) ⟨RingHom.injective _, fun c => by simpa using IsAlgClosed.exists_pow_nat_eq c (q_pos (𝔊 := 𝔊))⟩
    ⟨m.map e.symm, by ext; exact e.apply_symm_apply _⟩
  have key (j) (l : j ≤ w.length) : (b.ch (m.map (frob 𝔊)) j)⁻¹ * z.ch j ∈ G.I (𝔊.disc Ω) := by
    have := r (b.u.length + j) (by simpa)
    rw [G.chain_append _ _ fun _ => ite .., G.chain_congr _ (w := b.u) (w' := b.u) (μ' := μ) (by simp +contextual)] at this
    simpa [Ball.ch, z.ch_eq j, mul_assoc] using mul_mem this (q j l)
  refine ⟨m, ((close_pair (b.u ++ w) (b.u ++ w) (m.map (frob 𝔊)) m (b.u.length + w.length) b.u.length).σ_mem_iff
    (𝔖.lt (by have := b.le; have := 𝔖.roomy; omega))).1 ?_ |> cast (by rw [Over, map_chamber]), key⟩
  have := mul_mem (mul_mem (σ_mem (key _ le_rfl)) z.mem) (inv_mem (key 0 (by omega)))
  rw [z.frob] at this
  simpa [Ball.ch, Shtuka.ch, Shtuka.rel, σ_chain, mul_assoc] using this

end

theorem Ball.exists_moves (b : Ball 𝔖) (z : Path 𝔊.k 𝔖) : (∃ (m : _) (h : Over G 𝔊 b.u w m), (b.path h).Moves 1 z) ↔
    ∃ μ, (𝔊.const _ b.γ * G.chain (𝔊.disc 𝔊.k) b.u μ b.u.length)⁻¹ * z.ch 0 ∈ G.I (𝔊.disc 𝔊.k) :=
  ⟨fun ⟨m, _, p⟩ => ⟨teich 𝔊 (m.map (frob 𝔊)), by simpa [Ball.ch, chain_append_left] using p 0 (by omega)⟩,
    fun ⟨_, p⟩ => by simpa [Path.Moves] using b.exists_gallery z p⟩

theorem Path.nonempty_iso {y z : Path R 𝔖} {δ} (mem : δ ∈ 𝔖.Γ) (h : ∀ j ≤ w.length, (𝔊.const _ δ * y.ch j)⁻¹ * z.ch j ∈ G.I (𝔊.disc R)) :
    Nonempty (y.Iso z.toShtuka ⊥) := (Shtuka.exists_iso ((𝔊.const _ δ * y.frame)⁻¹ * z.frame)
  (by rw [eq_inv_mul_of_mul_eq y.frob, eq_inv_mul_of_mul_eq z.frob]; simp [mul_assoc])
  (fun j l => σ_mem (by simpa [Shtuka.ch, mul_assoc] using h j l)) ⟨δ, mem, by rw [mul_inv_cancel_left]⟩).nonempty

theorem hasTorus_of_inv_mul {R : Type} [CommRing R] {z : ι → Rˣ} {g} (m : (G.loopTorus z)⁻¹ * g ∈ G.ProUnipotentIwahori (loop R)) :
    G.HasTorus (loop R) PowerSeries.constantCoeff g z := by
  have : G.HasTorus (loop R) PowerSeries.constantCoeff (G.loopTorus z) z := by
    rw [loopTorus, MonoidHom.comp_apply]
    exact ⟨1, one_mem _, _, (one_mul _).symm, fun i => Units.ext (PowerSeries.constantCoeff_C _)⟩
  simpa only [mul_inv_cancel_left, mul_one] using this.mul (hasTorus_one m)

theorem Ball.value_eq (b : Ball 𝔖) {e f} (p : IsSection e f) {m m' : Gal R} (h : Over G 𝔊 b.u w m) (h' : Over G 𝔊 b.u w m') (χ : AddChar (Degree ι) R)
    (same : ∀ j ≤ w.length, (G.chamber (b.u ++ w) m (b.u.length + j) * G.loopTorus (shiftAt (b.u ++ w) χ (b.u.length + j)))⁻¹ *
      G.chamber (b.u ++ w) m' (b.u.length + j) ∈ G.ProUnipotentIwahori (loop R)) :
    f (b.path h').family = χ (∑ j, (𝔊.q * e j) • (Pi.single (b.u.length + j) 1, 0)) * f (b.path h).family := by
  obtain ⟨i, hi⟩ : ∃ i : (b.path h).Iso (b.path h').toShtuka ⊥, ∀ j, i.u j = ((χ.val_isUnit (Pi.single (b.u.length + j) 1, 0)).unit ^ 𝔊.q) ^ 𝔊.q
  refine ⟨Path.iso (one_mem _) (fun j => (shiftAt (b.u ++ w) χ (b.u.length + j) ^ 𝔊.q) ^ 𝔊.q)
    (fun j => ((χ.val_isUnit (Pi.single (b.u.length + j) 1, 0)).unit ^ 𝔊.q) ^ 𝔊.q) (fun j l => ?_) (fun j => ?_) _, by simp only [Path.iso, implies_true]⟩
  · have := hasTorus_σ ((close_pair (G := G) (b.u ++ w) (b.u ++ w) m m' (b.u.length + j) (b.u.length + j)).hasTorus
      (𝔖.lt (by have := b.le; have := 𝔖.roomy; omega)) (hasTorus_of_inv_mul (by simpa only [_root_.mul_inv_rev, mul_assoc] using same j l)))
    simpa [Ball.ch, σ_chain, mul_assoc] using this
  · funext i
    simp only [Pi.pow_apply, Pi.mul_apply, ← zpow_natCast, zpow_comm _ (𝔊.q : ℤ) (w[j].aff.root.co i), ← mul_zpow]
    congr 2; ext
    simp only [Units.val_mul, unit_zpow, shiftAt, IsUnit.unit_spec, ← add_assoc, charDeg_succ, χ.map_add_eq_mul]
    simp [List.getElem?_append_right]
  have : f (b.path h').family ^ 𝔊.q = (∏ j, i.u j ^ e j : Rˣ) * f (b.path h).family ^ 𝔊.q := p.iso (x := (b.path h).family) (y := (b.path h').family) i rfl
  have sum (g : Fin w.length → Degree ι) : χ (∑ j, g j) = ∏ j, χ (g j) := map_prod χ.toMonoidHom (fun j => Multiplicative.ofAdd (g j)) Finset.univ
  rw [← pow_q_inj (𝔊 := 𝔊), this, mul_pow, sum, ← Finset.prod_pow, Units.coe_prod]
  congr! 2 with j
  refine .trans ?_ congr($(unit_zpow χ _ _) ^ 𝔊.q)
  rw [← Units.val_pow_eq_pow_val, hi]
  simp only [← zpow_natCast, ← _root_.zpow_mul, mul_right_comm]

open RamanujanBound Variety
variable {E : Embedding 𝔖}

theorem Embedding.exists_scale (E : Embedding 𝔖) {y z : Path 𝔊.k 𝔖} {δ} (mem : δ ∈ 𝔖.Γ) (h : y.Moves δ z) :
    ∃ χ : AddChar E.P.G 𝔊.k, ∀ s : E.P.Form, E.eval z.family s.val = χ s.deg * E.eval y.family s.val := by
  obtain ⟨i⟩ := Path.nonempty_iso mem h
  choose u e using fun j => IsAlgClosed.exists_pow_nat_eq (i.u j).1 (q_pos (𝔊 := 𝔊))
  have ne (j : Fin w.length) : u j ≠ 0 := ne_zero_pow q_pos.ne' ((e j).trans_ne (Units.ne_zero _))
  refine ⟨⟨fun d => ∏ j, u j ^ E.weight d j, by simp, by simp [zpow_add₀, ne, Finset.prod_mul_distrib]⟩, fun s =>
    pow_q_inj.1 (((E.isSection s).iso (x := y.family) (y := z.family) i rfl).trans ?_)⟩
  simp only [AddChar.coe_mk, mul_pow, ← Finset.prod_pow, Units.coe_prod, Units.val_zpow_eq_zpow_val, ← e]
  simp only [← zpow_natCast, zpow_comm _ (𝔊.q : ℤ)]

namespace Germs.Model
variable (M : Model E.germ)

theorem exists_ratio (z : Path 𝔊.k 𝔖) {g a} (m : a ∈ M.X.deg (M.map.deg g)) : ∃ s t : E.P.Form, E.eval (Path.family z) s.val ≠ 0 ∧ t.deg = g + s.deg ∧
    ∀ y : Path 𝔊.k 𝔖, E.eval y.family s.val * (M.germ y).coords.eval a = E.eval y.family t.val := by
  obtain ⟨s, ne, t, mem, h⟩ := M.formal m z 1
  refine ⟨s, ⟨_, t, mem⟩, fun e => ne ((Coords.mem_pt _ s.mem).2 ((E.constantCoeff_eval ..).trans e)), rfl, fun y => ?_⟩
  simpa [sub_eq_zero] using! MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.1 (h y)

theorem scale {y z : Path 𝔊.k 𝔖} (χ : AddChar E.P.G 𝔊.k) (h : ∀ s : E.P.Form, E.eval z.family s.val = χ s.deg * E.eval y.family s.val) {g a}
    (m : a ∈ M.X.deg (M.map.deg g)) : (M.germ z).coords.eval a = χ g * (M.germ y).coords.eval a := by
  obtain ⟨s, t, ne, d, e⟩ := M.exists_ratio z m
  exact mul_left_cancel₀ ne (by rw [e, h, h, ← e, d, χ.map_add_eq_mul]; ring)

theorem eq_top_of_points [Algebra.FiniteType 𝔊.k R] {J : Ideal R} (h : ∀ a : R →ₐ[𝔊.k] 𝔊.k, ∃ r ∈ J, a r ≠ 0) : J = ⊤ := by_contra fun ne => by
  obtain ⟨M, _, le⟩ := J.exists_le_maximal ne
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing 𝔊.k (R ⧸ M)
  obtain ⟨r, m, ne⟩ := h ((IsAlgClosed.lift (R := 𝔊.k)).comp (Ideal.Quotient.mkₐ _ M))
  simp [Ideal.Quotient.eq_zero_iff_mem, le m] at ne

theorem ext_points [Algebra.FiniteType 𝔊.k R] {r s : R} (h : ∀ a : R →ₐ[𝔊.k] 𝔊.k, a r = a s) : r = s :=
  sub_eq_zero.1 <| ((isJacobsonRing_of_finiteType (A := 𝔊.k) (B := R)).out Ideal.isRadical_bot).le <| Ideal.mem_jacobson_bot.2 fun _ =>
    Ideal.span_singleton_eq_top.1 (eq_top_of_points (𝔊 := 𝔊) fun a => ⟨_, Ideal.mem_span_singleton_self _, by simp [h]⟩)

end Germs.Model

namespace Embedding.Moduli
open Germs.Model

theorem existsUnique_eval (M : E.Moduli) [Algebra.FiniteType 𝔊.k R] (x : Path R 𝔖) :
    ∃! φ : M.X.A →ₐ[𝔊.k] R, ∀ (a : R →ₐ[𝔊.k] 𝔊.k) f, a (φ f) = (M.germ (x.map a)).coords.eval f := by
  have (f : M.X.A) : ∃ r, ∀ a : R →ₐ[𝔊.k] 𝔊.k, a r = (M.germ (x.map a)).coords.eval f := by
    refine DirectSum.Decomposition.inductionOn M.X.deg ⟨0, by simp⟩ (fun {g} f => ?_) (fun _ _ ⟨r, p⟩ ⟨s, q⟩ => ⟨r + s, by simp [p, q]⟩) f
    obtain ⟨g, rfl⟩ := M.bijective.2 g
    let J : Ideal R :=
      { carrier := {s | ∃ r, ∀ a : R →ₐ[𝔊.k] 𝔊.k, a r = a s * (M.germ (x.map a)).coords.eval f}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun ⟨r, p⟩ ⟨s, q⟩ => ⟨r + s, by simp [p, q, add_mul]⟩
        smul_mem' := fun c _ ⟨r, p⟩ => ⟨c * r, by simp [p, mul_assoc]⟩ }
    refine (J.eq_top_iff_one.1 (eq_top_of_points (𝔊 := 𝔊) fun a => ?_)).imp (by simp)
    obtain ⟨s, t, ne, -, e⟩ := M.exists_ratio (x.map a) f.2
    exact ⟨E.eval x.family s.val, ⟨E.eval x.family t.val, by simp only [← (E.isSection _).path_map, e, implies_true]⟩, (E.isSection s).path_map x a ▸ ne⟩
  choose φ h using this
  refine ⟨⟨⟨⟨⟨φ, ?_⟩, fun _ _ => ?_⟩, ?_, fun _ _ => ?_⟩, fun _ => ?_⟩, fun a f => h f a, fun ψ e => AlgHom.ext fun f => ext_points fun a => (e a f).trans (h f a).symm⟩ <;>
    exact ext_points (𝔊 := 𝔊) (by simp [h])

theorem eval_eq (M : E.Moduli) {y z : Path 𝔊.k 𝔖} (χ : AddChar E.P.G 𝔊.k) (h : ∀ s : E.P.Form, E.eval z.family s.val = χ s.deg * E.eval y.family s.val) {g a}
    (m : a ∈ M.X.deg (M.map.deg g)) : (M.germ z).coords.eval a = χ g * (M.germ y).coords.eval a := M.scale χ h m

end Embedding.Moduli
end ArthurParameters.Carrier
