import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
theorem vertexGroup_a {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (p2 : p ≠ 2) (pr : ProP p F) {D : Subgroup F} (c : IsClosed (D : Set F))
    (nm : ∀ f, (∀ d ∈ D, f⁻¹ * d * f ∈ D) → f ∈ D) {g n} {α β : Fin g → D} {z : Fin n → D} (ms : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p α β z) {τ s} {q u : ℤ_[p]ˣ} (t : IsTwistedOuterPair τ s q) (s1 : ∀ d, d ∈ D ↔ s d ∈ D) (s2 : ∀ j, ∃ w ∈ D, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p (z j).1 u (w⁻¹ * s (z j) * w))
    (t1 : ∀ d ∈ D, τ (ofAdd 1) d ∈ D) (t2 : ∀ j, ∃ w ∈ D, τ (ofAdd 1) (z j) = w * z j * w⁻¹) : ∃ (M : MarkedSurfaceGroups.MarkedGroupWithDouble p) (ι : M.Q →* F) (τ' : _) (s' : _), Continuous ι ∧ Function.Injective ι ∧ ι.range = D ∧ M.g = g ∧ M.n + 1 = n ∧ Tm M τ' s' q u ∧
      (∀ y, s (ι y) = ι (s' y)) ∧ (∀ a y, τ a (ι y) = ι (τ' a y)) ∧ ∀ y j, ∀ w ∈ D, ι y ∈ Cyc (w * z j * w⁻¹) → y ∈ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.Cusp M.x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 ms.1
  obtain ⟨_, pD⟩ := compactSpace_and_proP_subgroup pr c
  obtain ⟨Y, i, i', r, t', o, db, one⟩ := MarkedSurfaceGroups.doubleExists_holds p D g n α β z p2 pD ms
  choose _ ε e1 e2 _ using fun j => exists_padicPower pD (z j) 1
  have cy : ∀ y, Continuous fun a : ℤ_[p] => τ (ofAdd a) y := fun y => t.1.comp (.prodMk_left y)
  have cy' : ∀ a, Continuous (τ a) := fun a => t.1.comp (.prodMk_right a)
  replace t1 : ∀ a, ∀ d ∈ D, τ (ofAdd a) d ∈ D := as_all (by simp only [Set.ofPred_forall]; exact isClosed_iInter fun d => isClosed_iInter fun _ => c.preimage (cy d)) (by simp) fun a h d m => by
    rw [ofAdd_add, map_mul]; exact h _ (t1 d m)
  choose w hw using fun a j => as_all (P := fun a => ∃ w : D, w * z j * w.1⁻¹ = τ (ofAdd a) (z j)) ((isCompact_range (f := fun w : D => w.1 * z j * w.1⁻¹) (by fun_prop)).isClosed.preimage (cy (z j))) ⟨1, by simp⟩ (fun a ⟨w, h⟩ =>
    (t2 j).elim fun v ⟨m, e⟩ => ⟨⟨_, t1 a v m⟩ * w, by rw [ofAdd_add, map_mul, mul_apply, e]; simp [← h, mul_assoc]⟩) a
  let S : Subgroup (MulAut F) := ⟨⟨⟨{k | ∀ d, d ∈ D ↔ k d ∈ D}, fun a b d => (b d).trans (a _)⟩, fun _ => .rfl⟩, fun {k} a d => by rw [a (k⁻¹ d)]; simp⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : S →* MulAut D, ∀ k y, (ρ k y).1 = k.1 y := ⟨.mk' (fun k => ⟨k.1.toEquiv.subtypeEquiv k.2, fun a b => Subtype.ext (map_mul k.1 a.1 b.1)⟩) fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨τ', hτ⟩ : ∃ τ' : _ →* S, ∀ a, (τ' a).1 = τ a := ⟨τ.codRestrict S fun a d => ⟨t1 a d, fun m => by simpa using t1 (-a.toAdd) _ m⟩, fun _ => rfl⟩
  have cs : ∀ k : S, Continuous k.1 → Continuous (ρ k) := fun k h => continuous_induced_rng.2 ((h.comp continuous_subtype_val).congr fun y => (hρ k y).symm)
  choose v v1 v2 using s2
  have h0 : ∀ a (y : D), τ a y = ρ.comp τ' a y := fun a y => hτ a ▸ (hρ _ y).symm
  have h1 : IsTwistedOuterPair (ρ.comp τ') (ρ ⟨s, s1⟩) q := ⟨continuous_induced_rng.2 ((t.1.comp (continuous_id.prodMap continuous_subtype_val)).congr fun y => h0 ..), cs _ t.2.1, fun a => by
    obtain ⟨f, h⟩ := t.2.2 a
    obtain ⟨k, e⟩ : ∃ k : S, k = ⟨s, s1⟩ * τ' (ofAdd a) * (⟨s, s1⟩ : S)⁻¹ * (τ' (ofAdd (q * a)))⁻¹ := ⟨_, rfl⟩
    replace h : k.1 = conj f := by simp [e, h, hτ]
    exact ⟨⟨f, nm f fun d m => (k.2 _).2 (by simpa [h, mul_assoc] using m)⟩, .trans (b := ρ k) (MulEquiv.ext fun y => Subtype.ext ((hρ k y).trans (DFunLike.congr_fun h y.1)).symm) (by simp [e])⟩⟩
  have h2 : ∀ j, ρ ⟨s, s1⟩ (z j) = ⟨v j, v1 j⟩ * ε j (ofAdd u) * (⟨v j, v1 j⟩ : D)⁻¹ := fun j => Subtype.ext ((hρ ..).trans (eq_mul_inv_of_mul_eq (inv_mul_eq_iff_eq_mul.1 ((mul_assoc ..).symm.trans
    (padicPower_unique (v2 j) (padicPower_map D.subtype continuous_subtype_val ⟨ε j, e1 j, e2 j, rfl⟩))))))
  have h3 : ∀ a j, ρ.comp τ' a (z j) = w a.toAdd j * ε j (ofAdd 1) * (w a.toAdd j)⁻¹ := fun a j => by rw [e2]; exact Subtype.ext ((h0 ..).symm.trans (hw _ j).symm)
  have h4 : ∀ (y : D) j, ∀ w ∈ D, y.1 ∈ Cyc (w * z j * w⁻¹) → y ∈ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.Cusp z := fun y j w m h => by
    obtain ⟨_, e⟩ := exists_subtype_mem_cyc pr c (M.mem_cyc_conj_iff₅.1 h)
    exact ⟨j, ⟨w, m⟩, M.mem_cyc_conj_iff₅.2 e⟩
  have h5 : ∀ a, Continuous (ρ.comp τ' a) := fun a => cs _ (hτ a ▸ cy' a)
  have h6 : ∀ y : D, s y = ρ ⟨s, s1⟩ y := fun y => (hρ ⟨s, s1⟩ y).symm
  generalize ρ.comp τ' = σ, ρ ⟨s, s1⟩ = s' at *
  let M : MarkedSurfaceGroups.MarkedGroupWithDouble p := ⟨D, g, n, α, β, z, ε, Y, i, i', r, t', o, pD, ms, fun j => ⟨e1 j, e2 j⟩, db, one⟩
  have h7 : M.RaisesMarksToPower s' u fun j => ⟨v j, v1 j⟩ := ⟨h1.2.1, h2⟩
  have h8 : ∀ a, M.RaisesMarksToPower (σ a) 1 (w a.toAdd) := fun a => ⟨h5 a, by rw [Units.val_one]; exact h3 a⟩
  have h9 : Tm M σ s' q u := ⟨h1, ⟨_, h7⟩, fun a => ⟨_, h8 a⟩⟩
  exact ⟨M, D.subtype, σ, s', continuous_subtype_val, Subtype.val_injective, D.range_subtype, rfl, rfl, h9, h6, h0, h4⟩
theorem auxGroupClaim_holds : TwistedPairRestrictsToVertex := by
  intro p _ F _ _ _ _ _ _ k n g G x p2 pr hG hR τ s q u N t ks kt v
  have : MeasureValuedCocycles.Pf F := {}
  obtain ⟨c, ms, zy⟩ := hG.1.1 v
  have key : ∀ (s : MulAut F) (u : ℤ_[p]ˣ), Continuous s → KeepsFlagsWithExponent s u G → ∃ f : F, (∀ d, d ∈ G.D v ↔ (conj f * s) d ∈ G.D v) ∧ ∀ j, ∃ w ∈ G.D v, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p (G.z v j).1 u (w⁻¹ * (conj f * s) (G.z v j) * w) := fun s u cs kp => by
    obtain ⟨f, a, b⟩ := keeps_flags_vertex_conjugators hG.1 kp
    refine ⟨(f v)⁻¹, by simpa using a v, fun j => ?_⟩
    obtain ⟨d, m, e⟩ := zy j
    obtain ⟨d', m', w⟩ := b (G.ev v j)
    rw [(G.ev v j).2] at m' w
    exact ⟨_, mul_mem (mul_mem ((a ..).1 m) m') (inv_mem m), by simpa [mul_assoc] using padicPower_conj d (as_ex pr (conj (f v * d')⁻¹ * s).toMonoidHom (show Continuous fun y => _ * s y * _ by fun_prop) (u := u) (by simpa [mul_assoc] using w) (M.mem_cyc_conj_iff₅.1 (e.le (M.b0_self _))))⟩
  obtain ⟨f, f1, f2⟩ := key s u t.2.1 ks
  obtain ⟨a, a1, a2⟩ := key _ 1 (t.1.comp (.prodMk_right _)) kt
  obtain ⟨τ', d, -, d1, d2, d3⟩ := sd_c pr (τ := τ.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (N : ℤ_[p])))) (t.1.comp ((continuous_const_mul (N : ℤ_[p])).prodMap continuous_id)) a
  replace d3 : ∀ z : ℤ_[p], τ' (ofAdd z) = conj (d (ofAdd z)) * τ (ofAdd (N * z)) := d3
  have e : τ' (ofAdd 1) = conj a * τ (ofAdd N) := by rw [d3, d1, mul_one]
  have nI : (conj : F →* _).range.Normal := ⟨by rintro _ ⟨q, rfl⟩ k; exact ⟨k q, MulEquiv.ext fun y => by simp⟩⟩
  have cs := t.2.1
  obtain ⟨M, ι, τ'', s', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := vertexGroup_a p2 pr c (fun f h => (hR.1 v v f h).2) ms (τ := τ') (q := q) ⟨d2, show Continuous fun y => f * s y * f⁻¹ by fun_prop, fun z => by
    have o : ∀ y : F, ((conj y : MulAut F) : _ ⧸ (conj : F →* _).range) = 1 := fun y => (QuotientGroup.eq_one_iff _).2 ⟨y, rfl⟩
    have := (QuotientGroup.eq_one_iff _).2 (t.2.2 (N * z))
    rw [← QuotientGroup.eq_one_iff, d3, d3, mul_left_comm (N : ℤ_[p])]
    simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, o, one_mul] using this⟩ f1 f2 (fun d m => e ▸ (a1 d).1 m) fun j => (a2 j).imp fun w h => ⟨h.1, e ▸ eq_mul_inv_of_mul_eq (inv_mul_eq_iff_eq_mul.1 ((mul_assoc ..).symm.trans (eq_of_padicPower_one h.2)))⟩
  refine ⟨M, ι, τ'', s', b1, b2, b3, b4, b5, b6, ⟨f⁻¹, fun y => by simp [← b7, mul_assoc]⟩, fun z => ⟨(d (ofAdd z))⁻¹, fun y => by simp [← b8, d3, mul_assoc]⟩, fun y y1 e h m => ?_⟩
  have fl : ∀ b (_ : G.vx b = v), ∀ w ∈ G.D v, w * ι y * w⁻¹ ∈ Cyc (G.y b) → y ∈ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.Cusp M.x := fun b o w i j => by
    obtain ⟨d, l, r⟩ := zy ((G.ev v).symm ⟨b, o⟩)
    rw [Equiv.apply_symm_apply] at r
    exact b9 y _ _ (inv_mem (mul_mem l i)) (SO.M.mem_cyc_conj_iff₅.2 (r.ge (SO.M.mem_cyc_conj_iff₅.2 (by simpa [mul_assoc] using j))))
  obtain ⟨o, i⟩ | ⟨o, i⟩ := hR.2.1 e v h _ (by simpa [map_eq_one_iff ι b2] using y1) m (by simpa [mul_assoc] using b3.le ⟨y, rfl⟩)
  · exact fl _ o.symm h i m
  rw [show G.c e = G.t e * (G.y (.inl (e, false)))⁻¹ * (G.t e)⁻¹ from (eq_inv_of_mul_eq_one_right (hG.1.2.1 e)).trans (by group)] at m
  exact fl _ o.symm _ i (SO.M.b0_min (inv_mem (SO.M.b0_self _)) (by simpa [mul_assoc] using SO.M.mem_cyc_conj_iff₅.1 m))
end ProPGrothendieck.SO.SurfaceGraphMultiplier
