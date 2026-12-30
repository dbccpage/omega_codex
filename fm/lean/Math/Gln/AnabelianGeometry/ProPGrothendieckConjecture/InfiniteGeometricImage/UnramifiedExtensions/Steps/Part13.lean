import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.InnerAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main

noncomputable section
namespace ProPGrothendieck.SO.W
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut ProPGrothendieck.SO.SurfaceGraphMultiplier Filter
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
theorem vertexCusp_a {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (p2 : p ≠ 2) (pr : ProP p F) {D : Subgroup F} (c : IsClosed (D : Set F))
    {g n} {α β : Fin g → D} {z : Fin n → D} (ms : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p α β z) : ∃ (M : MarkedSurfaceGroups.MarkedGroupWithDouble p) (ι : M.Q →* F), Continuous ι ∧ Function.Injective ι ∧ ι.range = D ∧ M.g = g ∧ M.n + 1 = n ∧ (∀ c, ∃ j, ι (M.x c) = z j) ∧
      ∀ y j, ∀ w ∈ D, ι y ∈ Cyc (w * z j * w⁻¹) → y ∈ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.Cusp M.x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 ms.1
  obtain ⟨_, pD⟩ := compactSpace_and_proP_subgroup pr c
  obtain ⟨Y, i, i', r, t', o, db, one⟩ := MarkedSurfaceGroups.doubleExists_holds p D g n α β z p2 pD ms
  choose _ ε e1 e2 _ using fun j => exists_padicPower pD (z j) 1
  have h4 : ∀ (y : D) j, ∀ w ∈ D, y.1 ∈ Cyc (w * z j * w⁻¹) → y ∈ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.Cusp z := fun y j w m h => by
    obtain ⟨_, e⟩ := exists_subtype_mem_cyc pr c (M.mem_cyc_conj_iff₅.1 h)
    exact ⟨j, ⟨w, m⟩, M.mem_cyc_conj_iff₅.2 e⟩
  exact ⟨⟨D, g, n, α, β, z, ε, Y, i, i', r, t', o, pD, ms, fun j => ⟨e1 j, e2 j⟩, db, one⟩, D.subtype, continuous_subtype_val, Subtype.val_injective, D.range_subtype, rfl, rfl, fun c => ⟨c, rfl⟩, h4⟩
theorem auxiliary_proposition_holds₂ : VertexFrameStatement := by
  rintro p _ F _ _ _ _ _ _ k n g G x p2 pr hG hR E _ _ _ _ _ j κ Γ ⟨K, Ω, _, _, _, _, _, A, _, π, pt, ex, ce, rfl⟩ u cu kp u1 v
  obtain ⟨cκ, kj, om⟩ := continuous_action_inner_and_open_of_ex ex
  obtain ⟨c, ms, zy⟩ := hG.1.1 v
  have key : ∀ (s : MulAut F) (u : ℤ_[p]ˣ), Continuous s → KeepsFlagsWithExponent s u G → ∃ f : F, (∀ d, d ∈ G.D v ↔ (conj f * s) d ∈ G.D v) ∧ ∀ j, ∃ w ∈ G.D v, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p (G.z v j).1 u (w⁻¹ * (conj f * s) (G.z v j) * w) := fun s u cs kp => by
    obtain ⟨f, a, b⟩ := keeps_flags_vertex_conjugators hG.1 kp
    refine ⟨(f v)⁻¹, by simpa using a v, fun j => ?_⟩
    obtain ⟨d, m, e⟩ := zy j
    obtain ⟨d', m', w⟩ := b (G.ev v j)
    rw [(G.ev v j).2] at m' w
    exact ⟨_, mul_mem (mul_mem ((a ..).1 m) m') (inv_mem m), by simpa [mul_assoc] using padicPower_conj d (as_ex pr (conj (f v * d')⁻¹ * s).toMonoidHom (show Continuous fun y => _ * s y * _ by fun_prop) (u := u) (by simpa [mul_assoc] using w) (M.mem_cyc_conj_iff₅.1 (e.le (M.b0_self _))))⟩
  obtain ⟨M, ι, b1, b2, b3, b4, b5, b6, b9⟩ := vertexCusp_a p2 pr c ms
  have ck : ∀ e, Continuous (κ e) := fun e => cκ.comp (.prodMk_right e)
  have cy : ∀ y, Continuous (κ · y) := fun y => cκ.comp (.prodMk_left y)
  let N : Subgroup E := ⟨⟨⟨{e | ∃ (s : MulAut M.Q) (τ : _), (∀ y, κ e (ι y) = ι (s y)) ∧ M.RaisesMarksToPower s (u e) τ}, fun ⟨s, _, a, b⟩ ⟨s', _, a', b'⟩ => ⟨s * s', _, fun y => by simp [a, a'], map_mul u .. ▸ MarkedSurfaceGroups.actsOnSecondHomologyBy_mul b b'⟩⟩,
    1, 1, by simp, continuous_id, fun c => by simpa using (M.lop c).2.symm⟩, fun {e} ⟨s, _, a, b⟩ => ⟨s⁻¹, _, fun y => (κ e).injective (by simp [a]), map_inv u _ ▸ MarkedSurfaceGroups.actsOnSecondHomologyBy_inv b⟩⟩
  have mN : ∀ e, e ∈ N ↔ (∀ y, κ e (ι y) ∈ G.D v ∧ κ e⁻¹ (ι y) ∈ G.D v) ∧ ∀ c, ∃ w, κ e (ι (M.x c)) = ι (w * M.u c (ofAdd (u e)) * w⁻¹) := fun e => ⟨fun m => let ⟨_, _, a, b⟩ := m; let ⟨_, _, a', _⟩ := inv_mem m
    ⟨fun y => ⟨b3.le ⟨_, (a y).symm⟩, b3.le ⟨_, (a' y).symm⟩⟩, fun c => ⟨_, (a _).trans (congrArg ι (b.2 c))⟩⟩, fun ⟨a, b⟩ => by
    choose s hs using fun y => b3.ge (a y).1
    choose s' hs' using fun y => b3.ge (a y).2
    choose τ b using b
    exact ⟨⟨⟨s, s', fun y => b2 (by simp [hs, hs']), fun y => b2 (by simp [hs, hs'])⟩, fun y z => b2 (by simp [hs])⟩, τ, fun y => (hs y).symm,
      (b1.isClosedEmbedding b2).isInducing.continuous_iff.2 (((ck e).comp b1).congr fun y => (hs y).symm), fun c => b2 ((hs _).trans (b c))⟩⟩
  have cN : IsClosed (N : Set E) := by
    rw [show (N : Set E) = (⋂ y, (κ · (ι y)) ⁻¹' G.D v ∩ (fun e => κ e⁻¹ (ι y)) ⁻¹' G.D v) ∩ ⋂ c, Prod.fst '' {z : E × M.Q | κ z.1 (ι (M.x c)) = ι (z.2 * M.u c (ofAdd (u z.1)) * z.2⁻¹)} from Set.ext fun e => (mN e).trans (by simp [-map_mul, -map_inv])]
    exact (isClosed_iInter fun y => (c.preimage (cy _)).inter (c.preimage ((cy _).comp continuous_inv))).inter (isClosed_iInter fun c => isClosedMap_fst_of_compactSpace _ (isClosed_eq ((cy _).comp continuous_fst)
      (b1.comp ((continuous_snd.mul ((M.lop c).1.comp (continuous_ofAdd.comp (Units.continuous_val.comp (cu.comp continuous_fst))))).mul continuous_snd.inv))))
  have iN : ∀ e q, κ e = conj (ι q) → e ∈ N := fun e q h => ⟨conj q, fun _ => q, fun y => by simp [h], show Continuous fun y => q * y * q⁻¹ by fun_prop, fun c => by simp [u1 e ⟨_, h.symm⟩, (M.lop c).2]⟩
  have ev : ∀ᶠ e in nhds 1, ∃ q, j q * e ∈ N := kp.mono fun e h => (key _ _ (ck e) h).imp fun f ⟨a, b⟩ => (mN _).2 (by
    rw [map_inv, map_mul κ, map_mul u, (kj f).1, u1 _ ⟨_, (kj f).1.symm⟩, one_mul]
    refine ⟨fun y => ⟨(a _).1 (b3.le ⟨y, rfl⟩), (a _).2 (by rw [apply_inv_self]; exact b3.le ⟨y, rfl⟩)⟩, fun c => ?_⟩
    obtain ⟨i, o⟩ := b6 c
    obtain ⟨w, m, t⟩ := b i
    obtain ⟨w, rfl⟩ := b3.ge m
    rw [← o] at t
    exact ⟨w, by rw [map_mul, map_mul, map_inv, ← padicPower_unique t (padicPower_map ι b1 ⟨_, (M.lop c).1, (M.lop c).2, rfl⟩)]; group⟩)
  choose s τ s1 s2 using fun e : N => e.2
  refine ⟨M, ι, N, (j.comp ι).codRestrict N fun q => iN _ q (kj _).1, .mk' s fun a b => MulEquiv.ext fun y => b2 (by simp [← s1]), b1, b2, b3, b4, b5, cN, ⟨K, Ω, _, ‹_›, _, _, ‹_›, A, ‹_›, π.comp N.subtype, pt,
    ⟨(ex.1.comp b1).subtype_mk _, fun a b h => b2 (ex.2.1 (congrArg Subtype.val h)), ex.2.2.1.comp continuous_subtype_val, Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (om _ ev) (by
      rintro _ ⟨e, ⟨q, m⟩, rfl⟩; exact ⟨⟨_, m⟩, by simp [(kj q).2]⟩)), le_antisymm (fun e m => ?_) (by rintro _ ⟨q, rfl⟩; exact (kj _).2), fun e q => Subtype.ext ((congrArg j (s1 e q).symm).trans (ex.2.2.2.2.2 ..))⟩,
    fun t i ⟨e, m⟩ => (ce t i ⟨e, m⟩).elim fun e h => ⟨⟨e, iN e 1 (by simp [h.2])⟩, h.1, MulEquiv.ext fun y => b2 ((s1 _ y).symm.trans (DFunLike.congr_fun h.2 _))⟩, rfl⟩, s1, fun e => ⟨_, s2 e⟩, ev, fun y y1 e h m => ?_⟩
  · obtain ⟨q, h⟩ := ex.2.2.2.2.1.le m
    obtain ⟨q, rfl⟩ := b3.ge (hR.1 v v q fun d m => by
      obtain ⟨y, rfl⟩ := b3.ge m
      simpa [← show j q = e from h, (kj q).1] using (((mN _).1 e.2).1 y).2).2
    exact ⟨q, Subtype.ext h⟩
  have fl : ∀ b (_ : G.vx b = v), ∀ w ∈ G.D v, w * ι y * w⁻¹ ∈ Cyc (G.y b) → y ∈ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.Cusp M.x := fun b o w i j => by
    obtain ⟨d, l, r⟩ := zy ((G.ev v).symm ⟨b, o⟩)
    rw [Equiv.apply_symm_apply] at r
    exact b9 y _ _ (inv_mem (mul_mem l i)) (SO.M.mem_cyc_conj_iff₅.2 (r.ge (SO.M.mem_cyc_conj_iff₅.2 (by simpa [mul_assoc] using j))))
  obtain ⟨o, i⟩ | ⟨o, i⟩ := hR.2.1 e v h _ (by simpa [map_eq_one_iff ι b2] using y1) m (by simpa [mul_assoc] using b3.le ⟨y, rfl⟩)
  · exact fl _ o.symm h i m
  rw [show G.c e = G.t e * (G.y (.inl (e, false)))⁻¹ * (G.t e)⁻¹ from (eq_inv_of_mul_eq_one_right (hG.1.2.1 e)).trans (by group)] at m
  exact fl _ o.symm _ i (SO.M.b0_min (inv_mem (SO.M.b0_self _)) (by simpa [mul_assoc] using SO.M.mem_cyc_conj_iff₅.1 m))
end ProPGrothendieck.SO.W
