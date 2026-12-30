import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.NarrowSplitting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.BaseEnlargement

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Summit.Diagonal.True Model
open Grand.Variety hiding Term
open Grand.Limit (IsConvex majorant)
open FormsAsCovers.Near.Line (pairVal)
open Submodule (span subset_span span_le)
open scoped Pointwise Grand.Volume

variable {P P' ι : Type} [Limit.Divisors P] [Limit.Divisors P'] {d d' : ℕ} {X : Model P d} {X' : Model P' d'}

def shared (c : X.F →ₒ X'.F) (π : P' → P) : Kind X' where
  Is a u := ∀ᶠ m in atTop, ∃ φ, c ((X.chart m).x φ) = a ∧ (fun p => X.val m (π p) φ) = u
  one := .of_forall fun _ => ⟨0, by simp, by simp; rfl⟩
  mul h k := (h.and k).mono <| by rintro _ ⟨⟨φ, rfl, rfl⟩, ψ, rfl, rfl⟩; exact ⟨φ + ψ, by simp [AddChar.map_add_eq_mul], by simp; rfl⟩

variable (X) in
theorem eventually_powers {U} (m : U ∈ X.systems 0) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ V in X.line.systems 0, ∃ N ∈ U, ∃ M ⊆ range (new X), X.line.IsSystem ε 0 M ∧ Under X.line.k ε V (tens M (up X '' N)) := by
  obtain ⟨⟨δ, z, sub⟩, η, q, scalars⟩ := And.intro ((hasBasis_systems 0).mem_iff.1 m) (exists_scalars (X := X.line) (Near.zero (X := X.line)).1 p)
  obtain ⟨θ, pos, l⟩ := exists_rat_btwn (lt_min (half_pos z) q)
  rw [lt_min_iff] at l
  obtain ⟨T, t⟩ := X.exists_near (X.isBig_first.smul pos).1
  have end' (q : ℚ) : X.line.Near (fun p => q * p.2) fun n G => G ((0, q) : X.E n × ℚ) :=
    .of_eq (fun _ => isPolytope_unit _) (.of_forall fun n => funext fun p => show X.lineVal n p (0, q) = _ by simp)
  have near : X.line.Near (((θ : ℝ) • X.first) ∘ Prod.fst) fun n G => T n (G.comp (.inl (X.E n) ℚ)) := X.self.toLine.near t
  refine (eventually_under .zero (near.add ((end' θ).sup (end' (-θ)))) ((X.line.isBig_first.smul pos).3.trans_eq (congrArg _ (funext fun x => ?_))) p).mono fun V h => ?_
  · simp [first_line, mul_add, abs_eq_max_neg, mul_max_of_nonneg _ _ pos.le]
  obtain ⟨i, h, sys⟩ := (h.and (tendsto_systems.1 t.tendsto_pad _ (half_pos z))).exists
  generalize e : (0 + _ : ∀ n, Val (X.line.E n) → ℝ) = Q at h
  have fin := (X.line.chart i.1).finite_grid i.2 (Q i.1)
  have le {ψ : X.E i.1 × ℚ} (m : ∀ G : Val (X.E i.1 × ℚ), G ψ ≤ Q i.1 G) (G : Val (X.E i.1)) (υ) : G ψ.1 + ψ.2 * υ ≤ T i.1 G + θ * |υ| := by
    subst e
    have : pairVal G υ ψ ≤ 0 + (T i.1 ((pairVal G υ).comp (.inl (X.E i.1) ℚ)) + max (pairVal G υ (0, θ)) (pairVal G υ (0, -θ))) := m _
    simpa [FormsAsCovers.Near.Line.pairVal_comp, abs_eq_max_neg, mul_max_of_nonneg _ _ pos.le] using this
  refine ⟨_, sub ((sys.narrow pos.le).mono (by linarith)), _, ?_, scalars i.1 _ (fin.image fun ψ => ((0, ψ.2) : X.E i.1 × ℚ)) (forall_mem_image.2 fun ψ m x => ?_),
    h.right ((under_move (k := X.line.k) (F := X.line.F) ((X.line.chart i.1).variety.finite_pad (Q i.1) i.2).countable TestsBoundedBy.odd).1.right (under_of_span ?_))⟩
  · rintro _ ⟨_, ⟨ψ, -, rfl⟩, rfl⟩; exact ⟨ψ.2, show _ = new X ψ.2 * up X ((X.chart i.1).x 0) by simp⟩
  · obtain ⟨_, _, e⟩ := t.2 i.1
    have := le m.2 0 x.2
    show X.val i.1 x.1 0 + ψ.2 * x.2 ≤ 0 + η * (X.weak x.1 + |x.2|)
    simp [e] at this ⊢; nlinarith [X.weak_pos x.1, abs_nonneg x.2]
  rintro _ ⟨_, ⟨_, ⟨ψ, m, rfl⟩, _, ⟨b, k, rfl⟩, rfl⟩, rfl⟩
  refine subset_span (mem_of_eq_of_mem (s := tens _ _) ?_ (mul_mem_tens ⟨_, ⟨ψ, m, rfl⟩, rfl⟩ ⟨_, ⟨_, ⟨ψ.1, ⟨m.1.1, fun G => by simpa using le m.2 G 0⟩, rfl⟩, b, k, rfl⟩, rfl⟩))
  have fix (J q) : QuaternionForms.moveHom J (new X q) = new X q := let ⟨g, e⟩ := QuaternionForms.exists_move_eq J (new X q); e.trans ((Line.rational X.k X.F ℚ).fixed g q)
  show od (new X ψ.2 * up X ((X.chart i.1).x ψ.1) * up X b) = ev (new X ψ.2 * up X ((X.chart i.1).x 0)) * _
  simp only [AddChar.map_zero_eq_one, map_one, mul_one, map_mul, ev, od, fix, mul_assoc]

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι] (B : Fibred 𝓖 X Unit) (B' : Fibred 𝓖 X' ι) (i : ι)
  (π : P' → P) (K : Kind X')

theorem exists_pointed : ∃ (S : Amalgam B'.L X'.F) (Ω : Type) (_ : Countable Ω) (𝒰 : Ultrafilter Ω) (φ : S.G →ₒ UltraPower X'.F 𝒰), ∀ a, φ (S.y a) = .diag 𝒰 a := by
  obtain ⟨_, _, U, Ψ, fix, h⟩ := B'.T.exists_point (isAmenable 𝓖 B'.two) le_rfl (B'.le <| B'.const <| B'.rat ·) (B'.values · |>.map (.id _) B'.le)
  obtain ⟨G, _, _, φ, _, -, -, lift⟩ := exists_serves ((UltraPower.diag U).comp (emb B'.L X'.F))
  obtain ⟨⟨x, a, b⟩, y, c, d⟩ := And.intro (lift X'.F Ψ fix) (lift X'.F (UltraPower.diag U) fun _ => rfl)
  let _ : Consts X'.F G := ⟨y⟩
  exact ⟨⟨G, (swaps_range B'.L G).mono (range_subset_iff.2 fun t => ⟨t, d t⟩), x, fun t => (b t).trans (d t).symm, fun S t =>
    (shadow_of_point fix h S.finite_toSet (by simp [← union_assoc, B'.T.top]) t).imp fun _ => .imp_right fun l s m => (l s m).trans_eq (by
      rw [← a, ← c, ← map_mul, φ.rank_map]; rfl)⟩, _, _, U, φ, c⟩

structure Core extends Wider X' B where
  factor (s) : change.hom (B.T.f () s) = B'.T.f i s
  flow : B'.Flows
  stable {t} : 0 < t → ∀ a, flow.hom t (emb Λ _ a) ∈ range (emb Λ X'.F)
  flow_x {t} : 0 < t → ∀ m φ, flow.hom t (change.hom ((X.chart m).x φ)) = change.hom ((X.chart m).x (t • φ))
  within : K.Within Λ
  splits : Splits X' Λ (.map (change.hom '' ·) (X.systems 0))
  first {D} : IsConvex D → D ∘ π ∈ (shared change.hom π).cone
  back : ∃ C > 0, ∀ p, ∃ x, π x = p ∧ X'.weak x ≤ C * X.weak p
  box : B.Z ∘ π ∈ K.cone
  maps : ∃ m f, B.chart.Maps (X'.chart m) (change.hom.comp (emb B.Ω X.F)) f ∧ ∀ p φ, X'.val m p (f φ) = X.val B.stage (π p) (B.exp φ)
  covers : ∃ D, IsConvex D ∧ ∃ E ∈ K.cone, majorant ≤ D ∘ π + E

namespace Core

variable {B B' i π K} (c : Core B B' i π K)

abbrev half : Half X X' (LinearMap.funLeft ℝ ℝ π) where
  change := c.change
  B := c.fibred.toFibration
  square := Fibred.square (exists_pointed c.fibred).choose
  point := (exists_pointed c.fibred).choose_spec
  grows δ p U u := ((c.fibred.exists_thick univ_mem).choose_spec.2 (exists_pointed c.fibred).choose δ p U u).imp fun _ h =>
    h.mono fun _ ⟨R, m, μ, z, _, h⟩ => ⟨R, m, μ, z, trivial, h⟩
  pull h := Kind.convex (c.first h)
  mono _ _ l _ := l _
  cone := K.cone
  convex := K.convex
  box := c.box
  base b := by
    obtain ⟨m, f, maps, val⟩ := c.maps
    convert! sections_systems (X := X') (A := B.chart.map c.lower) (φ := emb c.Small X'.F) (m := m) (f := f) (⟨·, (c.tower _).symm⟩)
      ⟨maps.x, maps.base.congr fun _ => image_comp (emb c.Small X'.F) c.lower.hom _⟩ (B.isPolytope_cube.natCast_smul b) using 2
    ext p; simp [Diagonal.Fibration.Z, Toric.seg, val]
  covers := c.covers
  split {D _ _ E _} cv m := by
    obtain ⟨⟨Q, q, has⟩, C, pos, back⟩ := And.intro (c.first cv) c.back
    refine Splits.exists_mixed (X := X') (L := c.Λ) (𝓖 := (moved X X' c.change).systems D) (𝓗 := (moved X X' c.change).systems D) c.splits
      (eventually_map.2 ((systems_finite 0).mono fun _ f => f.image _)) c.within q (E · |>.2) (fun W w => ?_)
      (by simpa only [add_zero] using systems_tens (X := moved X X' c.change) (D := D) tendsto_fst (tendsto_snd.mono_right (systems_moved c.change (Near.zero (X := X)).1))) m
    obtain ⟨ε, p, sub⟩ := (hasBasis_systems D).mem_iff.1 (systems_moved c.change cv w)
    obtain ⟨δ, z, scalars⟩ := exists_scalars (X := X) cv p
    refine (q.3 _ (div_pos z pos)).mono fun n near Ψ inside fin => ?_
    obtain ⟨m, h⟩ := (fin.eventually_all.2 fun _ m => (has n).is (inside m)).exists
    choose! φ e val using h
    rw [← image_congr e, ← image_image c.change.hom, ← image_image (X.chart m).x]
    refine sub (scalars m _ (fin.image φ) (forall_mem_image.2 fun ψ i p => ?_))
    obtain ⟨x, rfl, l⟩ := back p
    exact ((congrFun (val ψ i) x).trans_le (inside i _)).trans (sub_le_iff_le_add'.1 ((le_of_abs_le (near x)).trans (by grw [l, ← mul_assoc, div_mul_cancel₀ _ pos.ne'])))

set_option maxHeartbeats 800000 in
def line : Core B B'.line i (π ·.1) K.line :=
  have flow := c.flow.exists_line.choose_spec
  { toWider := c.toWider.line
    factor s := congrArg (up X') (c.factor s)
    flow := c.flow.exists_line.choose
    stable {t} p a := by
      refine field_le ((isSub_range (@emb _ X'.line.F _ _ c.toWider.line.consts).toRingHom).comap (c.flow.exists_line.choose.hom t).toRingHom) ?_ (c.fibred.range_large.le ⟨a, rfl⟩)
      rintro _ (⟨_, ⟨s, rfl⟩, rfl⟩ | ⟨q, rfl⟩)
      exacts [(c.fibred.mem_range_emb_large (c.stable p s)).imp fun _ e => e.trans ((flow t p).1 _).symm, (c.fibred.new_mem _).imp fun _ e => e.trans ((flow t p).2 q).symm]
    flow_x p m φ := ((flow _ p).1 _).trans (congrArg (up X') (c.flow_x p m φ))
    within := by
      rintro _ _ ⟨a, v, q, h, rfl, -⟩ ε p
      obtain ⟨δ, z, sub⟩ := (hasBasis_systems 0).mem_iff.1 (tendsto_image_line_systems X' (eventually_isSystem _ p))
      obtain ⟨r, sys, m⟩ := c.within h δ z
      refine ⟨(r.isUnit.map (up X')).unit, by simpa using! sub sys, mem_of_eq_of_mem (y := new X' q * up X' (a * r)) (by rw [map_mul]; exact mul_assoc ..) ?_⟩
      exact (@emb _ X'.line.F _ _ c.toWider.line.consts).toRingHom.range.mul_mem (c.fibred.new_mem q) (c.fibred.mem_range_emb_large m)
    splits U u ε p := by
      have q := half_pos p
      obtain ⟨δ, z, sub⟩ := (hasBasis_systems 0).mem_iff.1 (tendsto_image_line_systems X' (eventually_isSystem _ q))
      refine (eventually_powers X' (c.splits _ (image_mem_map (inter_mem u (systems_finite 0))) _ (lt_min z q)) q).mono ?_
      rintro V ⟨V', ⟨_, ⟨N, ⟨m, f : N.Finite⟩, rfl⟩, M, low, sys, h⟩, R, pow, r, k⟩
      replace h := (h.mono (min_le_right ..)).map (k := X'.k) (K := X'.line.k) (up X').toRingHom fun a => ⟨_, (X'.toLine.change.const a).symm⟩
      rw [OpHom.coe_toRingHom, image_tens, image_image] at h
      obtain ⟨g, e⟩ := exists_assoc
      exact ⟨_, m, _, @tens_range _ _ _ X'.line _ _ c.toWider.line.consts _ _ (pow.trans (range_subset_iff.2 c.fibred.new_mem)) (image_subset_iff.2 fun _ m => c.fibred.mem_range_emb_large (low m)),
        (r.tens (sub (sys.mono (min_le_left ..)))).mono (add_halves ε).le (add_zero 0).le, ((k.trans ((under_of_span subset_span).tens h)).mono (by linarith)).right
          (under_copy (finite_tens r.1 (finite_tens (sys.1.image _) (f.image _))).countable g⁻¹ (forall_tens.2 fun a i => forall_tens.2 fun b j c k =>
            mem_of_eq_of_mem (inv_smul_eq_iff.2 (by simp only [map_mul, smul_mul', e, mul_assoc])) (mul_mem_tens (mul_mem_tens i j) k)))⟩
    first h := Kind.pull_mem (K := shared c.change.hom π) (K' := shared c.toWider.line.change.hom (π ·.1)) X'.toLine
      (fun _ _ h => Eventually.mono (f := atTop) h fun _ ⟨φ, a, b⟩ => ⟨φ, congrArg (up X') a, congrArg (· ∘ Prod.fst) b⟩) (c.first h)
    back := c.back.imp fun _ => .imp_right fun h p => let ⟨x, e, l⟩ := h p; ⟨(x, 0), e, by simpa⟩
    box := K.fst_mem c.box
    maps := let ⟨m, f, h, e⟩ := c.maps; ⟨m, (X'.toLine.exp m).comp f, ⟨fun φ => (congrArg _ (h.x φ)).trans ((X'.toLine.maps m).x _),
      ((X'.slow m).tendsto_emb_image_sections.comp h.base).congr fun _ => image_image (up X') (c.change.hom.comp (emb B.Ω X.F)) _⟩, fun p φ => (congrFun (X'.toLine.val m _) p).trans (e ..)⟩
    covers := c.covers.imp fun _ => .imp_right fun ⟨E, m, l⟩ => ⟨_, add_mem (K.fst_mem m) (Kind.sup_mem (K.snd_mem 1) (K.snd_mem (-1))), fun p => by
      simpa [Line.majorant_eq, ← add_assoc, abs_eq_max_neg] using l p.1⟩ }

@[simp] theorem line_hom (a) : c.line.change.hom a = up X' (c.change.hom a) := rfl

def Shares (m) (ψ : X.E m) : Prop := ∃ k χ, c.change.hom ((X.chart m).x ψ) = (X'.chart k).x χ ∧ ∀ p, X'.val k p χ = X.val m (π p) ψ

variable {c} {m : ℕ} {ψ : X.E m}

theorem Shares.line : c.Shares m ψ → c.line.Shares m ψ
  | ⟨k, χ, e, v⟩ => ⟨k, _, (congrArg (up X') e).trans ((X'.toLine.maps k).x χ), fun p => (congrFun (X'.toLine.val k χ) p).trans (v _)⟩

theorem Shares.common : c.Shares m ψ → X'.self.embed (c.change.hom ((X.chart m).x ψ)) ∈ X'.self.secs ((X.val m · ψ) ∘ π) ∧
    ∀ t > 0, c.flow.hom t (c.change.hom ((X.chart m).x ψ)) = c.change.hom ((X.chart m).x (t • ψ)) := fun ⟨k, χ, e, v⟩ =>
  ⟨e ▸ ⟨_, X'.self.sec_le (v · |>.le) (X'.self.mem_of_chart (isPolytope_unit χ) ((X'.self.variety k).unit_mem fun _ => le_rfl)), rfl⟩, fun _ p => c.flow_x p m ψ⟩

end Core

end FormsAsCovers.Summit.Far.Halves
