import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck
private theorem z0_rel {Q : Type} [Group Q] {g n : ℕ} (h : g = 0) (a b : Fin g → Q) (x : Fin (n + 1) → Q) (r : CuspedSurfaceGroupWeights.rel a b x = 1) :
    x 0 * (List.ofFn fun c : Fin n => x c.succ).prod = 1 := by
  subst h
  simpa [CuspedSurfaceGroupWeights.rel, List.ofFn_succ] using r
private theorem z0_pow {Q I A : Type} [Group Q] [TopologicalSpace Q] [Ring A] [TopologicalSpace A] (k : MulAut Q) (ck : Continuous k) (x τ : I → Q) (o : I) (h0 : τ o = 1)
    (F : (I → A) → I → A) (h : ∀ c, k (x c) = τ c * x c * (τ c)⁻¹) (hF : ∀ l : Q →* Multiplicative A, Continuous l → ∀ c, (l (τ c)).toAdd = F (fun d => (l (x d)).toAdd) c) (m : ℕ) :
    ∃ t : I → Q, t o = 1 ∧ (∀ c, (k ^ m) (x c) = t c * x c * (t c)⁻¹) ∧ ∀ l : Q →* Multiplicative A, Continuous l → ∀ c, (l (t c)).toAdd = m * F (fun d => (l (x d)).toAdd) c := by
  induction m with
  | zero => exact ⟨1, rfl, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨t, t0, t1, t2⟩ := ih
    refine ⟨fun c => k (t c) * τ c, by simp [t0, h0], fun c => by simp [pow_succ', t1, h, mul_assoc], fun l cl c => ?_⟩
    have e := t2 (l.comp k.toMonoidHom) (cl.comp ck) c
    have e2 : (fun d => ((l.comp k.toMonoidHom) (x d)).toAdd) = fun d => (l (x d)).toAdd := funext fun d => by simp [h]
    rw [e2] at e
    rw [map_mul, toAdd_mul, hF l cl, Nat.cast_succ, add_mul, one_mul, ← e]
    rfl
theorem z0_holds : Z0 := by
  intro p _ X M hg
  obtain ⟨-, h3, ps⟩ := M.N.mo.resolve_right fun h => by have := h.1; omega
  have : IsEmpty (HandleIndex M.N.g) := by rw [hg]; infer_instance
  let e' : Fin M.N.n ≃ M.B.I := (Equiv.emptySum _ _).symm.trans M.N.e
  obtain ⟨o, ho⟩ := Fin.exists_succ_eq.2 (show Fin.last M.N.n ≠ 0 from fun h => by have := congrArg Fin.val h; simp at this; omega)
  obtain ⟨g1, g2, g3, -⟩ := M.gen
  have z0 : M.ζ 0 = 1 := by rw [g2]; rfl
  have z1 : ∀ c, X.z (M.e (.inr c)) = M.ζ c.succ := fun c => by rw [g2]; rfl
  have z2 : ∀ c : Fin M.N.n, M.f (M.N.v c.succ (.ofAdd 1)) = X.z (M.e (.inl (e' c))) := fun c => by rw [M.N.gen]; exact congrFun g1 _
  obtain ⟨f1, f2, f3, -, f5, -⟩ := M.auxiliaryFullCondition
  refine ⟨{
    k := M.N.n, o := o, B := M.B, e := (e'.sumCongr (.refl _)).trans M.e, e' := e', i := M.N.i, f := M.f, φ := M.φ, big := h3
    u := fun c => M.u (c.elim 0 Fin.succ)
    v := fun c => M.N.v (c.elim 0 Fin.succ)
    con := ⟨fun _ => ⟨M.con.1 _, M.N.con _⟩, M.con.2.1, M.con.2.2.1⟩
    gen := ⟨fun c => ⟨congrFun g1 _, M.N.gen c, fun s => ?_⟩, ?_, MonoidHom.ext fun s => by simpa [z0] using g3 0 s⟩
    lop := fun a c => ⟨(M.lop a _).1, fun d => ?_⟩
    cen := fun y a h => M.cen y a (X.geo.2.2.1 h)
    auxiliaryFullCondition := ⟨M.N.fu, f1, f2, Subgroup.map_le_iff_le_comap.2 f3.le, f5⟩
    psh := fun d h => ?_ }, ?_⟩
  · exact show X.z (M.e (.inr c)) * _ = _ * X.z (M.e (.inr c)) from z1 c ▸ g3 c.succ s
  · have := z0_rel hg _ _ _ M.N.ms.2.2.1
    simp only [M.N.gen] at this
    exact this
  · exact show X.κ a (X.z (M.e (.inr d))) * (X.z (M.e (.inr d)))⁻¹ ∈ _ from z1 d ▸ (M.lop a _).2
  · obtain ⟨_, ⟨b, hb, rfl⟩, t, s, s0, k⟩ := ps d.succ (by simpa [← ho] using h)
    let b' := M.B.j (M.N.i (t 0)⁻¹) * b
    have hb' : b' ^ p ∈ M.B.G := pow_mem (mul_mem (M.B.inn.2 ⟨_, rfl⟩) hb) p
    obtain ⟨τ, t0, t1, t2⟩ := z0_pow (M.B.κ b') (M.B.con.2.2.comp (Continuous.prodMk_right b')) (M.N.v · (.ofAdd 1)) (fun c => (t 0)⁻¹ * t c) 0 (by simp)
      (fun w c => if c = d.succ then s * w o.succ else if c = o.succ then s * w d.succ else 0)
      (fun c => by
        have := (k c).1
        simp only at this
        simp [b', (M.N.fu.2.2 1 _).2, -map_inv, this, mul_assoc])
      (fun l cl c => by
        have k0 := (k 0).2 l cl
        rw [if_neg d.succ_ne_zero.symm, ← ho, if_neg o.succ_ne_zero.symm] at k0
        rw [map_mul, map_inv, toAdd_mul, toAdd_inv, k0, (k c).2 l cl, ho]
        simp) p
    obtain ⟨a, a1, a2⟩ := M.sur (b' ^ p) τ t0 fun c => ⟨by rw [M.B.geo.2.2.1 hb', map_pow]; exact t1 c, fun l cl => ⟨_, t2 l cl c⟩⟩
    refine ⟨a, f3.ge (show M.φ a ∈ _ from a1 ▸ hb'), p * s, mul_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) s0, fun l cl c => ?_⟩
    change (l (X.κ a (X.z (M.e (.inr c))) / X.z (M.e (.inr c)))).toAdd = if c = d then p * s * (l (X.z (M.e (.inl (e' o))))).toAdd else if c = o then p * s * (l (X.z (M.e (.inl (e' d))))).toAdd else 0
    rw [z1, a2, mul_div_cancel_right, ← MonoidHom.comp_apply, t2 _ (cl.comp M.con.2.1), ← z2, ← z2]
    simp [mul_assoc]
  · refine congrArg (fun S => (⟨M.B, M.f, M.N.i, S⟩ : Σ B : Fr _, (B.Q →* X.Q) × (B.Q →* B.J) × Set B.Q)) ?_
    exact Function.Surjective.iUnion_comp (f := fun c : Option (Fin M.N.n) => c.elim 0 Fin.succ) (Fin.cases ⟨none, rfl⟩ fun c => ⟨some c, rfl⟩) fun c => Set.range (M.N.v c)
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
