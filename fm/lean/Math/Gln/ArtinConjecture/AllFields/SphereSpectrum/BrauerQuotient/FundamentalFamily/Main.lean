import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.FamilyQuotient
noncomputable section
open scoped Classical
open Function MulAction NumberField
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.F.IsSet
open Ch Ch.Fn ArtinAllFields.Cx
variable {p N n m : ℕ} [Fact p.Prime] [NeZero N] {K L 𝒜 𝒜' ℬ : Type} [Field K] [Field L] [NumberField K] [NumberField L] [IsTotallyComplex K] [IsTotallyComplex L]
  [MulAction (GeneralLinearOver L N) 𝒜] [MulAction (GeneralLinearOver L N) 𝒜'] [MulAction (GeneralLinearOver K N) ℬ] {i : K →+* L} {g : L →+* L} {s : 𝒜 → 𝒜} {s' : 𝒜' → 𝒜'} {e : ℬ → 𝒜}

structure _root_.ArtinAllFields.SphereSpectrum.BrauerQuotient.F.IsTop (f : List 𝒜 → Fun p N L) : Prop where
  mem : f ∈ fm p N L 𝒜 (dimX L N)
  cl : dF p N L 𝒜 f = 0
  gen : ∀ v, IsGen (f [v])

theorem _root_.ArtinAllFields.SphereSpectrum.BrauerQuotient.F.chainRestriction_id (z) : pl p N (.id L) z = z := funext fun _ => congrArg z (map_fix.2 fun _ _ => vertexEmbeddingMap_id _)

theorem _root_.ArtinAllFields.SphereSpectrum.BrauerQuotient.F.familyDifferential_reindex (π : 𝒜' → 𝒜) (x) : dF p N L 𝒜' (pb p N (.id L) π x) = pb p N (.id L) π (dF p N L 𝒜 x) := familyDifferential_familyPullback (by simp [chainRestriction_id])

theorem _root_.ArtinAllFields.SphereSpectrum.BrauerQuotient.F.rho_re {π : 𝒜' → 𝒜} (h : π ∘ s' = s ∘ π) (j x) :
    rho (pb p N g s') j (pb p N (.id L) π x) = pb p N (.id L) π (rho (pb p N g s) j x) :=
  (map_rho _ (fun x => funext fun a => by simp only [familyPullback_apply, chainRestriction_id, List.map_map, h]) j x).symm

variable (S : IsSet p N g s) (l : IsFixedFieldEmbedding p N i g)
include S l

theorem tEx (n) (lt : dimX K N < n) : TEx (dF p N L 𝒜) (pb p N g s) (fm p N L 𝒜) n := fun j x h k r w cl => by
  obtain ⟨ℬ, _, e, E, ker⟩ := S.full l
  obtain ⟨y, hy, th, d⟩ := (E.allStabilizersNeat_of_isEmb S.neat).exact_in (loc_thin (i := i) (e := e)) (fun z h y o a => (h a).mono fun _ h b m => o b (h b m)) lt.le
    (familyPullback_mem E.smul h) (pb_mem_thin_of_mem_fm h) (by rw [E.comm l h k, cl, rho_kill _ (E.familyPullback_familyPullback l)]) (absurd · lt.ne')
  obtain ⟨z, hz, inv, rfl⟩ := S.lift l E hy th
  obtain ⟨v, hv, e⟩ := S.prim (j := j) l (sub_mem h (familyDifferential_mem hz)) (by rw [map_sub, k, ← (S.cx l).comm hz, rho_inv inv, map_zero, sub_self])
    ((ker _).1 (by rw [map_sub, ← E.comm l hz (rho_inv inv 0), d, sub_self]))
  exact ⟨z, hz, rho_inv inv j, v, hv, by rw [e, add_sub_cancel]⟩

theorem iEx (sm : Smith p N g) (le : dimX K N ≤ dimX L N) (j) : IEx (dF p N L 𝒜) (pb p N g s) (fm p N L 𝒜) j (dimX L N + 1) := by
  obtain ⟨b, sm⟩ := sm
  have c := S.cx l
  refine c.iEx (b := b) (fun n lt x h cl => S.neat.exact (le_of_lt lt) h cl (by omega)) (fun n lt => S.tEx l n (by omega)) (fun n ge x h cl => ?_) j
  obtain ⟨ℬ, _, e, E, ker⟩ := S.full l
  have loc : IsLoc (LinearMap.eqLocus (pb p N g s) 1 ⊓ LinearMap.ker (pb p N i e)) := .inf
    ⟨fun y h => coboundary_familyPullback.symm.trans (congrArg cob h), fun y h => funext fun a => by rw [familyPullback_apply, List.length_map]; exact congrFun (h _) a⟩
    ⟨fun y h => (coboundary_familyPullback.symm.trans (congrArg cob h)).trans (map_zero ArtinSoluble.Z.K.cobHom), fun y h => funext fun a => by
      rw [familyPullback_apply, List.length_map]; exact congrFun (h _) a⟩
  obtain ⟨y, hy, q, d⟩ := (loc.inf loc_eqv).solve inf_le_right (c.rho_mem h 1) ⟨⟨rho_zero.1 c.rr, rho_kill _ (E.familyPullback_familyPullback l) _ _⟩, (c.rho_mem h 1).2.1⟩ cl
    fun r z q nil k _ => by
      obtain ⟨y, hy, d⟩ := sm (n + r) (by omega) (List 𝒜) (List.map s) S.smul.list (by simp [map_iter, S.pow]) z
        ⟨fun a => S.neat.sup nil (k a).1, q.2, congrFun₂ q.1.1, (ker z).1 q.1.2, fun a o => S.neat.list (by rintro rfl; exact o nil)⟩
        fun a => congrFun (cocompact_boundary_eq_tits_boundary (k a).1 ▸ (k a).2)
      have m a : y a ∈ cocompactChains p N L (n + r + 1) := (em (y a = 0)).elim (· ▸ zero_mem _) fun o => mem_bch_succ_of_sup_tits (hy.neat a o) (hy.sup a)
      exact ⟨y, ⟨⟨funext₂ hy.inv, (ker y).2 hy.free⟩, hy.eqv⟩, fun a => ⟨m a, (cocompact_boundary_eq_tits_boundary (m a)).trans (funext (d a))⟩⟩
  obtain ⟨w, hw, rfl⟩ := S.prim l hy (rho_zero.2 q.1.1) ((ker y).1 q.1.2)
  exact ⟨w, hw, d⟩

theorem strict (S' : IsSet p N g s') (sm : Smith p N g) (le : dimX K N ≤ dimX L N) {π : 𝒜' → 𝒜} {κ : 𝒜 → 𝒜'} (hπ : Over (.id L) N π) (hκ : Over (.id L) N κ)
    (sec : π ∘ κ = id) (co : π ∘ s' = s ∘ π) {f} (hf : IsTop f) (inv : pb p N g s' f = f) : ∃ x ∈ fm p N L 𝒜 (dimX L N), dF p N L 𝒜 x = 0 ∧
      rho (pb p N g s) 0 x = 0 ∧ Kb (dF p N L 𝒜') (pb p N g s') (fm p N L 𝒜') 0 (dimX L N) (f - pb p N (.id L) π x) := by
  have c := S.cx l; have c' := S'.cx l
  have m := familyPullback_mem hκ hf.mem
  have re x : pb p N (.id L) κ (pb p N (.id L) π x) = x := funext fun a => by simp [familyPullback_apply, chainRestriction_id, sec]
  obtain ⟨P, hP, dP⟩ := S'.neat.exact le_rfl (sub_mem (familyPullback_mem hπ m) hf.mem) (by simp [familyDifferential_reindex, hf.cl]) fun _ v => by
    simp only [Pi.sub_apply, familyPullback_apply, chainRestriction_id]; exact closed_family_vertex_sub_mem_null hf.mem hf.cl _ _
  obtain ⟨w, hw, dw⟩ := c.ib (j := 0) (x := pb p N (.id L) κ f) (S.iEx l sm le _) (S.tEx l _ (by omega)) (familyPullback_mem hκ (c'.rho_mem hP 0))
    (by rw [familyDifferential_reindex, c'.comm hP, dP, map_sub, rho_inv inv, sub_zero, rho_re co, re])
  have k : rho (pb p N g s) 0 (pb p N (.id L) κ f - dF p N L 𝒜 w) = 0 := by rw [map_sub, ← c.comm hw, dw, sub_self]
  have e : dF p N L 𝒜' (pb p N (.id L) π w - P) = f - pb p N (.id L) π (pb p N (.id L) κ f - dF p N L 𝒜 w) := by
    simp only [map_sub, dP, familyDifferential_reindex]; abel
  exact ⟨_, sub_mem m (c.mem hw), by simp [familyDifferential_reindex, hf.cl, c.dd hw], k,
    e ▸ c'.kb (S'.iEx l sm le _) (sub_mem (familyPullback_mem hπ hw) hP) (by rw [e, map_sub, rho_inv inv, rho_re co, k, map_zero, sub_self])⟩

theorem lead (lK : Low p N K) (lL : Low p N L) {c : Fun p N L} (gen : IsGen c) (dim : dimX K N + m + 1 = dimX L N) (o : m % 2 = 1) (E : IsEmb N i s e) (v₀ : ℬ)
    {f₀ : List ℬ → Fun p N K} (h₀ : IsTop f₀) {B} (st : IsSt (dF p N L 𝒜) (pb p N g s) (fm p N L 𝒜) (dimX K N) m B)
    (ne : ∀ v, rho (pb p N g s) m (B m) [v] ∉ null p N L (dimX L N)) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∃ y ∈ fm p N L 𝒜 (dimX K N + 1), pb p N g s y = y ∧ pb p N i e (dF p N L 𝒜 (B 0 - y)) = u • f₀ := by
  have hx : _ ∈ fm p N L 𝒜 (dimX K N) := familyDifferential_mem (st.mem 0)
  have nz v : pb p N i e (dF p N L 𝒜 (B 0)) [v] ∉ null p N K (dimX K N) := fun k => ne (e v) (by
    have at' j x : rho (pb p N g s) j x [e v] = _ := rho_at (a := [e v]) (E.list [v])
    have d r : dl p N L (B r [e v]) = -dF p N L 𝒜 (B r) [e v] := by rw [familyDifferential_singleton (st.mem r), neg_neg]
    have := l.top_null lK lL (S.neat (e v)) gen dim (B := fun r => (-1 : ZMod p) ^ r • B r [e v])
      ⟨fun r => Submodule.smul_mem _ _ (family_singleton_mem_cocompact_chains (st.mem r) _), by simp [d, ← at', st.inv], fun r lt => by simp [d, st.step r lt, at', pow_succ]⟩ o
      (by rw [pow_zero, one_smul, d, map_neg]; exact neg_mem k)
    rwa [map_smul, Submodule.smul_mem_iff _ (by simp), ← at'] at this)
  have hb := familyPullback_mem E.smul hx
  have cl := E.comm l hx st.inv
  rw [familyDifferential_familyDifferential (st.mem 0), map_zero] at cl
  obtain ⟨u, hu⟩ := (h₀.gen v₀).gen _ (family_singleton_mem_cocompact_chains hb v₀) (by rw [← neg_eq_zero, ← familyDifferential_singleton hb, cl]; rfl)
  have hd := sub_mem hb (Submodule.smul_mem _ u h₀.mem)
  have cd : dF p N K ℬ (pb p N i e (dF p N L 𝒜 (B 0)) - u • f₀) = 0 := by simp [cl, h₀.cl]
  obtain ⟨y, hy, dy⟩ := (E.allStabilizersNeat_of_isEmb S.neat).exact le_rfl hd cd fun _ v => (Submodule.sub_mem_iff_left _ hu).1 (closed_family_vertex_sub_mem_null hd cd v v₀)
  obtain ⟨z, hz, inv, rfl⟩ := S.lift l E hy (thin_all (pb_mem_thin_of_mem_fm hx) (fun v k => nz v (k ▸ zero_mem _)) hy.1)
  exact ⟨u, by rintro rfl; rw [zero_smul, sub_zero] at hu; exact nz _ hu, z, hz, inv, by
    rw [map_sub, map_sub, ← E.comm l hz (rho_inv inv 0), dy, sub_sub_cancel]⟩

theorem main (S' : IsSet p N g s') (sm : Smith p N g) (lK : Low p N K) (lL : Low p N L) (dim : dimX K N + m + 1 = dimX L N) (o : m % 2 = 1)
    {π : 𝒜' → 𝒜} {κ : 𝒜 → 𝒜'} (hπ : Over (.id L) N π) (hκ : Over (.id L) N κ) (sec : π ∘ κ = id) (co : π ∘ s' = s ∘ π) {f} (hf : IsTop f)
    (inv : pb p N g s' f = f) (E : IsEmb N i s e) (v₀ : ℬ) {f₀ : List ℬ → Fun p N K} (h₀ : IsTop f₀) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∃ B, IsSt (dF p N L 𝒜) (pb p N g s) (fm p N L 𝒜) (dimX K N) m B ∧ pb p N i e (dF p N L 𝒜 (B 0)) = u • f₀ ∧
      ∃ H ∈ fm p N L 𝒜' (dimX L N + 1), rho (pb p N g s') 0 H = 0 ∧ f = pb p N (.id L) π (rho (pb p N g s) m (B m)) + dF p N L 𝒜' H := by
  obtain ⟨x, hx, cl, k, H, hH, kH, dH⟩ := S.strict l S' sm (by omega) hπ hκ sec co hf inv
  have ev : rho (pb p N g s) (m + 1) = rho _ 0 := rho_mod (by omega)
  obtain ⟨B, st, z, hz, kz, rfl⟩ := (S.cx l).stair (m := m) (S.tEx l) (dim ▸ hx) cl (ev ▸ k)
  rw [show dimX K N + m + 2 = dimX L N + 1 by omega] at hz
  have mem := add_mem hH (familyPullback_mem hπ hz)
  have top : f = pb p N (.id L) π (rho (pb p N g s) m (B m)) + dF p N L 𝒜' (H + pb p N (.id L) π z) := by simp only [map_add, dH, familyDifferential_reindex]; abel
  obtain ⟨u, ne, y, hy, ky, ld⟩ := S.lead l lK lL (hf.gen (κ (e v₀))) dim o E v₀ h₀ st fun v k => (hf.gen (κ v)).ne (by
    rw [top, Pi.add_apply, familyDifferential_singleton mem, familyPullback_apply, chainRestriction_id, List.map_singleton, show π (κ v) = v from congrFun sec v]
    exact add_mem k (neg_mem (Submodule.mem_map_of_mem (family_singleton_mem_cocompact_chains mem _))))
  obtain ⟨B', st', a, b⟩ := (S.cx l).shift st hy ky
  exact ⟨u, ne, B', st', a ▸ ld, _, mem, by rw [map_add, kH, rho_re co, ← ev, kz, map_zero, add_zero], b ▸ top⟩

end ArtinAllFields.SphereSpectrum.BrauerQuotient.F.IsSet
