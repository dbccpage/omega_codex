import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SequencesToScales
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.CornerBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryContraction.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.PowerRank

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Short

open CategoryTheory RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Filter Topology Transport Transport.Frame Robustness.Ranks Finset
open FormsAsCovers.Language.Thick (coh len_coh)
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {E : Y.Cx H} {a h k Φ : Deg H} {D : Set (P → ℝ)} {K m : ℝ}

local notation "𝐀" => Y.all.rich H

variable (E Φ) in
def IsTrivial : Prop := ∀ t : ℝ, 0 ≤ t → Nonempty (E ≅ (Shear.tw _ _ (t • Φ)).obj E)

theorem isTrivial_of_lies {u} (l : Scales.Lies u E) (m : u ⊔ 0 ∈ Deg H) (pos : 0 ≤ Φ.1) (apart : ∀ p, 0 < u p → Φ.1 p = 0) : IsTrivial E Φ := fun t p =>
  let y := (Y.all.cox H).form (t • Φ)
  ⟨@asIso _ _ _ _ (Shear.sec y.cen y.g E) (@isIso_of_reflects_iso _ _ _ _ _ _ _ (ObjectProperty.ι _)
    (l.avoids (g := t • Φ) m (smul_nonneg p pos) fun q o => mul_eq_zero_of_right _ (apart q o)) _)⟩

theorem isTrivial_zero (z : Φ = 0) : IsTrivial E Φ := fun t _ => by
  rw [z, smul_zero]; exact ⟨ObjectProperty.isoMk _ (((Y.all.axes H).twistZero _).app E.obj).symm⟩

theorem form_annihilates_id_of_nonneg (p : 0 ≤ a.1) (k : KilledByEquation a E) : Grand.GradedComplexes.Kills ((Y.all.cox H).form a) (𝟙 E.obj) :=
  (Lift.kills_iff (f := 𝟙 E)).2 ((Category.id_comp _).trans ((congrArg (Shear.sec · a E) (Subtype.ext (Line.form_x p))).trans ((killedByEquation_iff p).1 k)))

theorem IsTrivial.hl (e : IsTrivial E Φ) (t : ℝ) (a j) : E.obj.hl (a + t • Φ) j = E.obj.hl a j := by
  have key {t : ℝ} (p : 0 ≤ t) (a) : E.obj.hl (a + t • Φ) j = E.obj.hl a j := Eq.trans (b := ((Shear.tw _ _ (t • Φ)).obj E).obj.hl a j) (by simp)
    (Large.cohomologyLength_congr₂ ((ObjectProperty.ι _).mapIso (e t p).some.symm) a j)
  exact (le_total 0 t).elim (key · a) fun n => (key (neg_nonneg.2 n) (a + t • Φ)).symm.trans (congrArg (E.obj.hl · j) (by module))

theorem IsTrivial.regular (e : IsTrivial E Φ) (am : IsAmple 𝐀 k) (reg : Regular 𝐀 (k + k) E) (t : ℝ) : Regular 𝐀 (k + t • Φ) E := fun g dom j ne => by
  have twist {a} (l : Dom 𝐀 k a) : Regular 𝐀 k ((Shear.tw _ _ a).obj E) := fun b m j n => by simpa using reg (m.add l) j n
  have self : Dom 𝐀 k k := .of_nef am.nef (by simp)
  obtain l | l := ne.lt_or_gt
  · rw [← e.hl (-t), show g + -t • Φ = (-1 : ℤ) • (k + t • Φ - g) + k by module]
    exact .trans (by simp) (Fibres.Polytope.homologyLength_eq_zero_of_regular (twist self) am dom.2 (.inr rfl) (j := j) (by omega))
  · rw [← e.hl t, show g + t • Φ = (1 : ℤ) • (k + t • Φ + g) + -k by module]
    exact .trans (by simp) (Fibres.Polytope.homologyLength_eq_zero_of_regular (twist self.neg) am dom.1 (.inl rfl) (j := j) (by omega))

theorem dom_abs (l : Dom 𝐀 h a) {c : ℝ} (le : |c| ≤ K) : Dom 𝐀 (K • h) (c • a) := .of_le l.nef (l := le) <| by
  obtain p | p := le_total 0 c
  exacts [(abs_of_nonneg p).symm ▸ l.smul p, (abs_of_nonpos p).symm ▸ (l.smul (neg_nonneg.2 p)).neg.congr]

theorem IsTrivial.rows (e : IsTrivial E Φ) (n : ℕ) (j) : Nonempty (coh j E ≅ (coh j E).twist (n • Φ)) :=
  Nat.cast_smul_eq_nsmul ℝ n Φ ▸ ⟨(Ordinary.spaces _ _ [] j).mapIso (e n n.cast_nonneg).some ≪≫ (Rate.Fast.rows_tw j _ E).some⟩

theorem isoError_iso {M N : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)} (i : M ≅ N) (a b s) : isoError (M.act a b s) = isoError (N.act a b s) := by
  have := congrArg rank (i.hom.comm a b s)
  rw [isoError_eq, isoError_eq, len_congr (asIso (i.hom.app a)), len_congr (asIso (i.hom.app b))]
  rw [← rank_comp_mono (M.act a b s) (i.hom.app b), this, rank_epi_comp]

theorem isOver_next {M : Y.Mod H} (𝔸 : Axes (Y.all.deg H) d) {c} (o : Summit.Model.Over.IsOver M a) (z : Sheaf.defect 𝔸 M a (a + 𝔸.h) c = 0) : Summit.Model.Over.IsOver M (a + 𝔸.h) := by
  obtain ⟨_, ι, o⟩ := o
  obtain ⟨n, j, o⟩ := Summit.Model.IsEven.pi (β := Fin (d + 1)) (ρ := fun c => Summit.Model.Over.mul M a a (Y.const c)) (ι := ι) o
  let f : (Fin (d + 1) → M.obj a) →ₗ[Y.Cᵐᵒᵖ] M.obj (a + 𝔸.h) := ∑ i, (M.act a (a + 𝔸.h) (𝔸.x i)).hom ∘ₗ .proj i
  refine ⟨n, o.quot (ρ' := fun c => (Summit.Model.Over.mul M (a + 𝔸.h) (a + 𝔸.h) (Y.const c)).hom) (f := f) (GaussianFoundations.Laurent.UltraPower.mk_surjective _) ?_ fun c v => ?_⟩
  · let p := LinearMap.proj (R := Y.Cᵐᵒᵖ) (φ := fun _ : Sheaf.KoszulIndex d => M.obj (a + 𝔸.h)) univ
    rw [← Transport.Frame.gauge_eq]
    refine le_zero_iff.1 (le_trans (QuaternionForms.Gauge.mono _ (show ⊤ ≤ (Sheaf.kos 𝔸 M (a + 𝔸.h) c).ker.map p from
      fun v _ => ⟨Pi.single univ v, funext fun U => ?_, by simp [p]⟩) ?_) ((QuaternionForms.Gauge.map_le _ p ..).trans z.le))
    · rw [Sheaf.kos_apply]
      exact sum_eq_zero fun i _ => by rw [Pi.single_eq_of_ne fun e : U.erase i = univ => notMem_erase i U (e ▸ mem_univ i), map_zero, smul_zero]
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    change Sheaf.kos _ _ _ _ v univ ∈ _
    rw [Sheaf.kos_apply]
    exact sum_mem fun i _ => zsmul_mem (K := f.range) (LinearMap.mem_range.2 ⟨Pi.single i (v (univ.erase i)), by simp [f, Pi.single_apply, apply_ite]⟩) _
  simp only [f, LinearMap.sum_apply, map_sum, Summit.Model.Over.mul, sub_self]
  exact sum_congr rfl fun i _ => comm_apply ((toTwistF _ _ (𝔸.cen i) 𝔸.h).app M) _ (v i)

theorem IsTrivial.fine (e : IsTrivial E Φ) (am : IsAmple 𝐀 k) (nef : Φ ∈ (𝐀).nef) (f : IsFine D ((6 * d + 34 : ℝ) • k) E) : IsFine ∅ (k + Φ) E := by
  have reg := e.regular (am.smul (show (0 : ℝ) < 3 * d + 17 by positivity)) (by rw [← add_smul]; convert f.regular using 2; ring)
  have self : Dom 𝐀 k k := .of_nef am.nef (by simp)
  refine ⟨fun g dom => reg 1 ((dom.add (.zero ((𝐀).nef.smul_mem (show (0 : ℝ) ≤ 3 * d + 16 by positivity) am.nef))).congr (by module) (add_zero _)), f.thick,
    ⟨rowsOf E, ⟨fun _ => (pointsIso _).inv.app _, fun _ _ _ => (pointsIso _).inv.naturality _⟩, fun a dom => ⟨IsIso.epi_of_iso ((pointsIso _).inv.app _), ?_⟩⟩, nofun⟩
  obtain ⟨𝔸, _, eq⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = k + (k + Φ + a) := ⟨(am.add dom.1).axes, inferInstance, by simp⟩
  have step : Dom 𝐀 ((3 : ℝ) • k + (2 : ℝ) • Φ) 𝔸.h := (((self.add self).add (.of_nef (h := Φ) nef (by simp))).add dom).congr (by module) (by rw [eq]; module)
  have next := isOver_next 𝔸 (f.lies.rows (a := -(k + k)) (((self.add self).neg.add (.zero ((𝐀).nef.smul_mem (show (0 : ℝ) ≤ 6 * d + 32 by positivity) am.nef))).congr (by module) (add_zero _)))
    (le_zero_iff.1 ((defect_le (X := E) (x := 0) fun p l => ((reg (2 * (d + 5))).irreg (((dom_abs step (c := p) (K := d + 5) (mod_cast l)).add (self.add self).neg).congr (by module)
      (by module))).le).trans (by simp)))
  rw [eq, show -(k + k) + (k + (k + Φ + a)) = a + 1 • Φ by module] at next
  let i : rowsOf E ≅ (rowsOf E).twist (1 • Φ) := (rowModuleFunctor _ _).mapIso (e.rows 1 0).some
  exact Summit.Model.Over.IsOver.sub (M := (rowsOf E).twist (1 • Φ)) (by simpa only [Summit.Model.Over.IsOver, Summit.Model.Over.mul, sub_self] using! next) i.hom
    (by simp [(ModuleCat.mono_iff_ker_eq_bot (i.hom.app a)).1 inferInstance])

variable (d) in
def slower (c : ℝ) (ω : ℝ → ℝ) (x : ℝ) : ℝ := (1 + cost d 1) * if c * x ≤ 1 then ω (c * x) else 1

theorem tendsto_slower {c ω} (pos : 0 < c) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) : Tendsto (slower d c ω) (𝓝[>] 0) (𝓝 0) := by
  have t := ((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))
  have := (lim.comp (tendsto_nhdsWithin_iff.2 ⟨t, eventually_mem_nhdsWithin.mono fun _ => mul_pos pos⟩)).const_mul (1 + cost d 1)
  rw [mul_zero] at this
  exact this.congr'
    ((t.eventually_le_const one_pos).mono fun x l => by simp [slower, l])

theorem IsTrivial.modulus (e : IsTrivial E Φ) {c ω} (nef : k ∈ (𝐀).nef ∧ Φ ∈ (𝐀).nef) (less : h - k ∈ (𝐀).nef) (pos : 0 < c) (more : c • h - (k + Φ) ∈ (𝐀).nef) (mod : HasModulus h ω m E) :
    HasModulus (k + Φ) (slower d c ω) (cost d 1 * m) E := by
  have dom : Dom 𝐀 ((1 : ℝ) • h) k := .of_nef nef.1 (by rwa [one_smul])
  have h0 : h ∈ (𝐀).nef := by simpa using add_mem less nef.1
  have := cost_twist_constant_pos d 1
  have small : size (k + Φ) E ≤ cost d 1 * m := le_trans (le_of_eq (sum_congr rfl fun n _ => tsum_congr fun j => by
    rw [len_coh, len_coh, smul_add, ← Nat.cast_smul_eq_nsmul ℝ n Φ, e.hl])) ((size_le h0 dom E).trans (by grw [mod.size]))
  refine ⟨small, fun x i => ?_⟩
  unfold slower
  split_ifs with l
  · have same (g s) : loss (k + Φ) g s E = loss k g s E := sum_congr rfl fun n _ => tsum_congr fun j => by
      rw [isoError_iso (e.rows n j).some (n • k), smul_add, add_right_comm]
    rw [show thinAt (k + Φ) x E = thin (injective Y H) k (x • (k + Φ)) E by simp only [thinAt, thin, same]]
    refine (Transport.thin_le h0 dom (injective Y H) (x • (k + Φ)) E).trans ?_
    grw [Transport.thin_le_thinAt (x := c * x) h0 ((𝐀).nef.smul_mem i.1.le (add_mem nef.1 nef.2)) (by convert (𝐀).nef.smul_mem i.1.le more using 1; module) l,
      mod.thin _ ⟨mul_pos pos i.1, l⟩]
    exact le_of_eq (by ring)
  exact (thin_le_size (A := 𝐀) (add_mem nef.1 nef.2) (.of_abs (add_mem nef.1 nef.2) ((abs_of_pos i.1).trans_le i.2)) _ E).trans (by grw [small]; exact le_of_eq (by ring))

open Main Fibres Summit.Boundary Layers Joint in
theorem exists_contracted {c : ℝ} {ω z v} (fine : IsFine D h E) (mod : HasModulus h ω m E) (big : X.IsBig H.1) (am : IsAmple (X.self.all.rich H) h)
    (few : AreSmall X.self D (slight d • h)) (nef : IsConvex Φ.1) (pos : 0 ≤ Φ.1) (apart : Φ.1 = 0 ∨ ∃ u ∈ D, ∀ p, 0 < u p → Φ.1 p = 0) (c0 : 0 ≤ c)
    (under : IsConvex (c • h.1 - Φ.1)) (mem : z ∈ D) (le : z ≤ v) :
    ∃ k : Deg H, k.1 = (6 * d + 34 : ℝ)⁻¹ • h.1 + Φ.1 ∧ IsFine (insert v ∅) k E ∧ HasModulus k (slower d (1 + c) ω) (cost d 1 * m) E := by
  have dies {g : Deg H} := annihilates_of_fine_sheaf (Z := g) fine big am few
  have e : IsTrivial E Φ := apart.elim (isTrivial_zero <| Subtype.ext ·) fun ⟨u, m, apart⟩ => by
    obtain ⟨p, g, rfl, -⟩ := few u m
    have eq : g.1⁺ = g := posPart_eq_self.2 p
    exact isTrivial_of_lies ((Scales.lies_iff_nil (Set.mem_of_eq_of_mem eq g.2)).2 (Tests.Mods.nil_of_kills
      ((congrArg (fun a => Grand.GradedComplexes.Kills ((Y.all.cox H).form a) (𝟙 E.obj)) (Subtype.ext eq)).mpr (form_annihilates_id_of_nonneg (a := g) p (dies m))))) (Set.mem_of_eq_of_mem eq g.2) pos apart
  have one : (1 : ℝ) ≤ 6 * d + 34 := by linarith [d.cast_nonneg (α := ℝ)]
  have less : IsAmple 𝐀 ((6 * d + 34 : ℝ)⁻¹ • h) := am.smul (by positivity)
  have rest := IsConvex.const_mul (show IsConvex h.1 from am.nef) (sub_nonneg.2 (inv_le_one_of_one_le₀ one))
  obtain ⟨p, g, rfl, -⟩ := few z mem
  exact ⟨(6 * d + 34 : ℝ)⁻¹ • h + Φ, rfl,
    (e.fine less nef ((smul_inv_smul₀ (one_pos.trans_le one).ne' h).symm ▸ fine)).on p (dies mem) le, e.modulus ⟨less.nef, nef⟩
    (rest.congr fun _ => by dsimp; ring) (by positivity) ((rest.add under).congr fun _ => by dsimp; ring) mod⟩

end FormsAsCovers.Summit.Far.Short
