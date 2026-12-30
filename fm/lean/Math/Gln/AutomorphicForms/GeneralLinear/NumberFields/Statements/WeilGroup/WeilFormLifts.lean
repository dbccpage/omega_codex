import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.WeilGroup.LanglandsQuotient

open NumberField Filter RamanujanSelberg Topology Matrix
open QuaternionForms (WeilGroup)
open SemidirectProduct (inr)
open Multiplicative (ofAdd)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Weil2.Lift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted GeneralLinearForms.Main.Top GeneralLinearForms.Twisted.AsaiFrobeniusLemmas
open GeneralLinearForms.WeilForms (IC heckeCharacterSystem Pre s_hecke)
open GeneralLinearForms.WeilForms.WeilFormLifts (mem_iff trace)
open GeneralLinearForms.WeilForms.Unb (Line)
open GeneralLinearForms.Local (LG CompletionLanglandsSubgroup Good.deg_pow)
open GeneralLinearForms.GoodFieldModel.WeilGroup₄
variable {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [Field E] [NumberField E] [IsGalois K N] {p : Nat.Primes}

theorem h11 : WeilForms.St_class := WeilForms.s_class WeilForms.s_ideles (WeilForms.s_rules WeilForms.s_ideles)

section
variable {F : Pre} {w : F.W} {D : Twisted.Datum K N} {i : N →+* Qbar} {m : ℕ} (r : Param (F.WeilFormLGroup D i) m) {G G' : F.WeilFormLGroup D i} {M : GoodFieldModel.Model} {θ : M.Z →ₜ* F.W} {e : Qbar →+* PadicAlgCl p}
theorem isLocal (fd : GoodFieldModel.GoodFieldModelHypotheses M) (T : Tied M F θ) (B : F.Basic) {g : LG p} (a : F.Matches M.fam e g w) {d : ℕ} (hd : WeilGroup.deg g.1 = d) : F.IsLocal e d w := by
  intro E _ _ j v hw hv
  obtain ⟨x, hx⟩ := ((fd.rules E).2.2.2 p).1.all e
  obtain ⟨b, c⟩ := loc fd T B p e x hx
  exact (c E j v d _ hv).1 ⟨g, (mem_iff a j).1 hw, hd, (WeilForms.WeilFormLifts.same s_hecke a (b g)).2 E j hw⟩

theorem exists_match (fd : GoodFieldModel.GoodFieldModelHypotheses M) (T : Tied M F θ) (W : F.IsWeil) {d : ℕ} (a : F.IsLocal e d G.1.2) :
    ∃ (g : LG p) (G' : F.WeilFormLGroup D i), WeilGroup.deg g.1 = d ∧ ActsAs₂ (e.comp i) g G.1.1.right ∧ G'.1.1 = G.1.1 ∧ F.Matches M.fam e g G'.1.2 ∧ IsConj (r G) (r G') := by
  obtain ⟨E, _, _, j, hj, h⟩ := h11 F W K N D i m r G
  obtain ⟨x, hx⟩ := ((fd.rules E).2.2.2 p).1.all e
  obtain ⟨b, c⟩ := loc fd T W.1.basic p e x hx
  obtain ⟨v, hv⟩ := ((fd.named E).2 p (e.comp j)).1
  obtain ⟨g, hg, hd, k⟩ := (c E j v d _ hv).2 (a E j v hj hv)
  obtain ⟨o, h⟩ := h _ ((mem_iff (b g) j).2 hg) k
  exact ⟨g, ⟨(G.1.1, θ (x⁻¹ * M.j p g * x)), o⟩, hd, fun y => (congrArg e (o y)).trans ((b g).1 _), rfl, b g, h _ rfl fun _ _ _ _ => rfl⟩

theorem pos_eq (fd : GoodFieldModel.GoodFieldModelHypotheses M) {d : ℕ} (h : F.IsLocal e d w) : F.pos w = Real.log (((p : ℕ) : ℝ) ^ d) := by
  obtain ⟨v, hv⟩ := ((fd.named ℚ).2 p (e.comp (algebraMap ℚ Qbar))).1
  obtain ⟨x, a, b⟩ := h ℚ _ v (Pre.mem_H_rat _ _) hv
  rw [Pre.pos, a, SteinbergRankThree.Line.Frozen.pos_atFin, b, Real.log_inv, neg_neg]

theorem line (T : Tied M F θ) (B : F.Basic) (D : Twisted.Datum K N) (i : N →+* Qbar) : ∃ L : Line (F.WeilFormLGroup D i), ∀ G, (L.π G).toAdd = F.pos G.1.2 := by
  have A := B.2 ℚ (algebraMap ℚ Qbar)
  have c := (Pre.continuous_weilFormLGroup_iff (F := F) (D := D) (i := i)).1 continuous_id
  have cr : Continuous M.Z.real := (Isometry.of_dist_eq M.Z.dist_real).continuous
  refine ⟨⟨⟨.mk' (fun G => ofAdd (F.pos G.1.2)) fun G G' => (congrArg GaussianFoundations.Ideles.pos (A.mul _ (Pre.mem_H_rat _ _) _ (Pre.mem_H_rat _ _))).trans (GaussianFoundations.Ideles.pos_mul ..),
      GaussianFoundations.Ideles.continuous_pos.comp (A.proper.continuous.comp (c.2.subtype_mk fun _ => Pre.mem_H_rat _ _))⟩,
    ⟨.mk' (fun t => ⟨(1, θ (M.Z.real t.toAdd)), Pre.over_one.2 (Automorphic.Curve.real_mem (H := (F.H i).comap θ.toMonoidHom) (Pre.isOpen_H.preimage θ.continuous) _)⟩)
      fun s t => Subtype.ext (by simp [M.Z.real_add]), Pre.continuous_weilFormLGroup_iff.2 ⟨continuous_const, θ.continuous.comp cr⟩⟩,
    fun t => (T.pos _).trans (M.Z.pos_real _), fun t G => Subtype.ext (Prod.ext ((one_mul _).trans (mul_one _).symm) ?_), ?_⟩, fun _ => rfl⟩
  · obtain ⟨z, e⟩ := T.onto G.1.2
    change θ _ * G.1.2 = G.1.2 * θ _
    rw [← e, ← map_mul, ← map_mul, M.Z.real_comm]
  · rw [(Topology.IsInducing.induced _).isCompact_iff]
    convert isCompact_univ.prod ((M.Z.isCompact_ker.image θ.continuous).inter_right (Pre.isClosed_H (i := i.comp (algebraMap K N))))
    · ext ⟨U, w⟩
      refine ⟨?_, fun ⟨_, ⟨z, a, e⟩, h⟩ => ?_⟩
      · rintro ⟨G, h, e⟩
        obtain rfl : G.1.2 = w := congrArg Prod.snd e
        obtain ⟨z, e⟩ := T.onto G.1.2
        exact ⟨trivial, ⟨z, (T.pos z).symm.trans (e ▸ h), e⟩, Pre.Over.mem G.2⟩
      · obtain ⟨σ, o⟩ := Pre.exists_over h
        obtain rfl : θ z = w := e
        exact ⟨⟨(⟨U, σ⟩, θ z), o⟩, (T.pos z).trans a, rfl⟩
    · infer_instance
end

variable {W : CommonWitness} {F : Candidate} {θ : W.M.Z →ₜ* F.W} {D : Twisted.Datum K N} {P : ∀ k, Isobaric (D.E k)} {i : N →+* Qbar} {m : ℕ}

instance : TopologicalSpace (F.pre.WeilFormLGroup D i) := (fun G : Pre => (inferInstance : TopologicalSpace (G.WeilFormLGroup D i))) F.pre

theorem chi_loc (g : Good E) {e : Qbar →+* PadicAlgCl p} {x : W.M.Z} (hx : ∀ a, W.M.e p (W.M.gal x a) = e a) (ε : E →+* Qbar) (Y : Isobaric E) (a : LG p) :
    W.L.χ ε Y (x⁻¹ * W.M.j p a * x) = W.M.fam (e.comp ε) Y.roots a := by
  rw [← ((W.api E g).bijection ε).move Y x, show x * (x⁻¹ * W.M.j p a * x) * x⁻¹ = W.M.j p a by group]
  refine (((W.api E g).fin _ p a).2 Y).trans ?_
  congr 1
  exact RingHom.ext fun b => hx _

variable (P) in
def Val (z : W.L.Z) (G : F.pre.WeilFormLGroup D i) : Prop := F.Matches W.L z G.1.2 ∧ ∀ k (x : D.X k) (j : ℕ), G.1.1.right ^ j • x = x → cycleEntryTrace G.1.1 k x j = W.L.χ (i.comp (D.em k x)) (P k) (z ^ j)

theorem val_trace (w : F.pre.IsWeil) (r : Param (F.pre.WeilFormLGroup D i) m) {z : W.L.Z} {G G' : F.pre.WeilFormLGroup D i} (a : Val P z G) (b : Val P z G') : (r G).val.trace = (r G').val.trace :=
  trace (WeilForms.WeilFormLifts.conj r h11 w (same a.1 b.1) a.2 b.2)

variable (T : Tied W.M F.pre θ) (w : F.pre.IsWeil) (gd : ∀ k, Good (D.E k)) (hP : ∀ k, (P k).roots = D.δ k)
include T w gd hP

theorem param : ∃ Ψ : W.L.sub (i.comp (algebraMap K N)) →ₜ* F.pre.WeilFormLGroup D i, ∀ z, Val P z.1 (Ψ z) ∧ (Ψ z).1.2 = θ z.1 := by
  obtain ⟨G⟩ := exists_global W.M W.liftingCondition.rules D fun k => .inl (gd k)
  obtain ⟨y, hy⟩ := WeilGroupSeparation.exists_y W.M i
  have c₀ : W.toScene.Carries (y * G.y₀) (i.comp (algebraMap K N)) := fun a => by rw [map_mul, AlgEquiv.mul_apply, G.hy₀, hy]; rfl
  have c (k x) : W.toScene.Carries (y * G.y k x) (i.comp (D.em k x)) := fun a => by rw [map_mul, AlgEquiv.mul_apply, G.hy, hy]; rfl
  let J := GoodField₂.Group.iso c₀
  let Ψ : W.L.sub (i.comp (algebraMap K N)) →ₜ* F.pre.WeilFormLGroup D i :=
    { toFun z := ⟨(G.P (J z), θ z.1), fun a => by
        rw [T.gal, ← hy, ← hy, ← AlgEquiv.mul_apply (W.M.gal z.1), ← map_mul]
        exact G.gal y z.1 (J z).2 a⟩
      map_one' := Subtype.ext (by simp)
      map_mul' u v := Subtype.ext (Prod.ext (by simp) (map_mul θ ..))
      continuous_toFun := continuous_induced_rng.2 ((G.cont.comp J.continuous).prodMk (θ.continuous.comp continuous_subtype_val)) }
  exact ⟨Ψ, fun z => ⟨⟨matches_of T w.1.1 _, fun k x j h => (G.cy y z.1 (J z).2 k x j h).trans (chi_eq (c k x) (hP k ▸ G.tr k) _).symm⟩, rfl⟩⟩

variable {Ψ : W.L.sub (i.comp (algebraMap K N)) →ₜ* F.pre.WeilFormLGroup D i} (hΨ : ∀ z, Val P z.1 (Ψ z) ∧ (Ψ z).1.2 = θ z.1) (gK : Good K)
include hΨ gK

theorem fin (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) : ∃ J : CompletionLanglandsSubgroup ((e.comp i).comp (algebraMap K N)) →* W.L.sub (i.comp (algebraMap K N)), ∀ g,
    Pre.Val W.M.fam e (Subtype.val g) (Ψ (J g)) ∧ ∀ Y : Isobaric K, W.M.fam ((e.comp i).comp (algebraMap K N)) Y.roots (Subtype.val g) = W.L.χ (i.comp (algebraMap K N)) Y (J g) := by
  obtain ⟨x, hx⟩ := ((W.liftingCondition.rules K).2.2.2 p).1.all e
  have mt := (loc W.liftingCondition T w.1.1 p e x hx).1
  let J : CompletionLanglandsSubgroup ((e.comp i).comp (algebraMap K N)) →* W.L.sub (i.comp (algebraMap K N)) := .mk' (fun g => ⟨x⁻¹ * W.M.j p g * x, (Transfers.mem _ _ _).2 fun a =>
    (congrArg (fun s : Qbar ≃ₐ[ℚ] Qbar => s _) (T.gal _)).symm.trans (Pre.mem_H.1 ((mem_iff (mt g) (i.comp (algebraMap K N))).2 g.2) a)⟩) fun g h => Subtype.ext (by simp [mul_assoc])
  refine ⟨J, fun g => ?_⟩
  obtain ⟨v, e'⟩ := hΨ (J g)
  have m : F.pre.Matches W.M.fam e g (Ψ (J g)).1.2 := by rw [e']; exact mt g
  refine ⟨⟨⟨fun y => (congrArg e ((Ψ (J g)).2 y)).trans (m.1 _), fun k c j h => (v.2 k c j h).trans ?_⟩, m⟩, fun Y => (chi_loc gK hx (i.comp (algebraMap K N)) Y g).symm⟩
  rw [← SubgroupClass.coe_pow, ← map_pow, ← hP]
  exact chi_loc (gd k) hx (i.comp (D.em k c)) (P k) (g.1 ^ j)

theorem satake (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) (Q a) (ht : Local.PlaceOf (e.comp i) Q) (good : D.Good Q a) : ∃ G : F.pre.WeilFormLGroup D i, Pre.IsSatake e Q G := by
  have br := bridge W.liftingCondition K N D fun k => .inl (gd k)
  obtain ⟨J, hJ⟩ := fin T w gd hP hΨ gK p e
  obtain ⟨g, hg, hd⟩ := (((W.liftingCondition.named K).2 p _).2 _ (s_dec K N p _ Q ht).1).1.2
  have v := (hJ ⟨g, hg⟩).1
  exact ⟨_, ht, ⟨a, good, (br p _ Q a 1 g _ ht good (by simpa using hd) v.1.1).1 v.1⟩, isLocal W.liftingCondition T w.1.basic v.2 hd⟩

theorem sat (r : Param (F.pre.WeilFormLGroup D i) m) {Y : Isobaric K} (hY : W.L.IsParameter _ Y (r.comp Ψ)) (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) (Q G) :
    Pre.IsSatake e Q G → ∀ b, Satake Y (Q.under (𝓞 K)) b ↔ b = (r G).val.charpoly.roots ∧ ∀ I, Pre.IsInertia e I → r I = 1 := fun ⟨ht, ⟨a, good, cls⟩, lc⟩ => by
    have br := bridge W.liftingCondition K N D fun k => .inl (gd k)
    have vc : ∀ {g} {G G' : F.pre.WeilFormLGroup D i}, Pre.Val W.M.fam e g G → Pre.Val W.M.fam e g G' → IsConj (r G) (r G') :=
      fun a b => WeilForms.WeilFormLifts.conj r h11 w (WeilForms.WeilFormLifts.same s_hecke a.2 b.2) a.1.2 b.1.2
    obtain ⟨J, hJ⟩ := fin T w gd hP hΨ gK p e
    have sph := fun a => (W.api K gK).sph Y p _ _ a (s_dec K N p _ Q ht).1
    let t := e.comp i
    let l := Ψ.toMonoidHom.comp J
    have hl : ∀ g, Pre.Val W.M.fam e (Subtype.val g) (l g) := fun g => (hJ g).1
    have tl : ∀ g, W.M.fam (t.comp (algebraMap K N)) Y.roots (Subtype.val g) = (r (l g)).val.trace := fun g => ((hJ g).2 Y).trans (hY _)
    clear_value l
    have zero : ∀ (g : LG p) τ, WeilGroup.deg g.1 = 0 → ActsAs₂ t g τ → D.Value W.M.fam t g (inr τ) := fun g τ d h => by
      refine (br p t Q a 0 g (inr τ) ht good (by simpa using d) h).2 ⟨(fr_iff s_dec ht τ 0).2 ⟨g, by simpa using d, h⟩, fun i x k e _ he => ?_⟩
      obtain rfl : e = 0 := by simpa [(one_lt _).ne'] using he.symm
      rw [cycleEntryTrace, ← map_pow, SemidirectProduct.left_inr]
      simp [FunctorialLifts₂.ps, card (good i x)]
    have kill : (∀ I, Pre.IsInertia e I → r I = 1) ↔ ∀ g, WeilGroup.deg (Subtype.val g).1 = 0 → r (l g) = 1 := by
      refine ⟨fun k g d => ?_, fun k I hI => ?_⟩
      · let I : F.pre.WeilFormLGroup D i := ⟨(inr (l g).1.1.right, (l g).1.2), (l g).2⟩
        have := vc (hl g) (G' := I) ⟨zero _ _ d (hl g).1.1, (hl g).2⟩
        rwa [k I ⟨rfl, isLocal W.liftingCondition T w.1.basic (hl g).2 d⟩, isConj_one_left] at this
      · obtain ⟨g, G', d, h, e', mt, cj⟩ := exists_match r W.liftingCondition T w hI.2
        have e'' : G'.1.1 = inr I.1.1.right := e'.trans (SemidirectProduct.ext hI.1 rfl)
        have := cj.trans (vc ⟨e'' ▸ zero g _ d h, mt⟩ (hl ⟨g, lies_mem h⟩))
        rwa [k _ d, isConj_one_left] at this
    rw [kill]
    have back : (∀ g, WeilGroup.deg (Subtype.val g).1 = 0 → r (l g) = 1) → Satake Y (Q.under (𝓞 K)) (r G).val.charpoly.roots := fun k => (sph _).2 fun g hg j d => by
      obtain ⟨g₁, G', d₁, h₁, e', mt, cj⟩ := exists_match r W.liftingCondition T w lc
      have v := (br p t Q a 1 g₁ _ ht good (by simpa using d₁) h₁).2 cls
      lift g to CompletionLanglandsSubgroup (t.comp (algebraMap K N)) using hg
      lift g₁ to CompletionLanglandsSubgroup (t.comp (algebraMap K N)) using lies_mem h₁
      have d₀ : WeilGroup.deg ((g₁ ^ j)⁻¹ * g).1.1 = 0 := by
        have e : WeilGroup.deg (g₁ ^ j).1.1 + WeilGroup.deg ((g₁ ^ j)⁻¹ * g).1.1 = WeilGroup.deg (g₁ ^ j * ((g₁ ^ j)⁻¹ * g)).1.1 := rfl
        rw [mul_inv_cancel_left, d, Good.deg_pow d₁] at e
        simpa using e
      rw [tl, ← mul_inv_cancel_left (g₁ ^ j) g, map_mul, map_mul, k _ d₀, mul_one, map_pow, map_pow, ← trace ((cj.trans (vc ⟨e' ▸ v, mt⟩ (hl g₁))).pow j), ← uni_pow]
      rfl
    refine fun b => ⟨fun h => ?_, fun ⟨e, k⟩ => e ▸ back k⟩
    have k : ∀ g, WeilGroup.deg (Subtype.val g).1 = 0 → r (l g) = 1 := fun g d => LanglandsGroupStatements.ArtinRepresentations₂.eq_one_of_trace _ <| by
      rw [← tl, (sph b).1 h g g.2 0 (by simpa using d), ← (sph b).1 h 1 (Subgroup.one_mem _) 0 (by simp)]
      simpa using tl 1
    exact ⟨h.2.symm.trans (back k).2, k⟩

theorem unique {S : Pl K → Prop} (h : ∀ (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) Q (G : F.pre.WeilFormLGroup D i), Pre.IsSatake e Q G → S (Q.under (𝓞 K))) : ∀ᶠ v in cofinite, S v := by
  filter_upwards [(cls W.liftingCondition K N D fun k => .inl (gd k)).ae] with v g
  obtain ⟨Q, rfl⟩ := (s_fr K N).onto v
  obtain ⟨p, t, pl⟩ := (W.liftingCondition.named N).1 Q
  obtain ⟨x, hx⟩ := ((W.liftingCondition.rules N).2.2.2 p).1.ex t
  obtain ⟨y, hy⟩ := WeilGroupSeparation.exists_y W.M i
  obtain rfl := emb_comp hy hx
  obtain ⟨G, hG⟩ := satake T w gd hP hΨ gK p _ Q _ pl (g Q rfl).1
  exact h p _ Q G hG

end GeneralLinearForms.MainStatements₂.Weil2.Lift
