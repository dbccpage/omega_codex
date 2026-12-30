import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalConstancy
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LatticePresentations.RegularLatticeQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.FreeLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.CoveringLattices

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far
open Filter Topology Diagonal Diagonal.LatticeTranslates
open Grand.Limit (Divisors IsConvex majorant)
open scoped NNReal

variable {P J : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d}

theorem Boxes.IsFree.lattice_le {A : Native X} {Γ ρ} (h : Boxes.IsFree A Γ ρ) (L : A.Limit) {a m : P → ℝ} {Z} {g : J → P → ℝ} (up : ∀ j, 0 ≤ g j) (cv : IsConvex m)
    (room : IsConvex (a - (d + 1) • m)) (kills : Γ (a - m) ≤ Z) (O D) : L.lattice g O (Γ a) (Γ a) (D - m) ≤ L.lattice g O (Γ a) Z D := by
  obtain ⟨s, mem, le⟩ := h.spans room cv
  have first : L.lim (Γ a) ≤ L.hull Z m := by
    refine (L.mono ((h.mono (sub_add_cancel ..).ge).trans le)).trans ((Finset.apply_sup_eq_sup_comp L.lim L.tends.sup L.tends.bot).trans_le (Finset.sup_le fun i _ => ?_))
    rw [Function.comp_apply, ← L.tends.map, Submodule.map_le_iff_le_comap]
    exact fun v k => mem_spanned (X.self.steady_mem (mem i)) (L.mono ((h.mono (le_of_eq (by module))).trans kills) k)
  rw [L.lattice_self up]
  exact le_iSup_of_le .none (spanned_le fun s k _ x => spanned_keeps (Eq.subst (motive := (s ∈ X.self.wide.sec ·)) (by simp only [Option.elim]; abel) k) (first x))

namespace Short
open Main

variable {G : Given} {C : Choices G} {α : Type} [Fintype α] {turn : (α → Cover.Model.Special G.n) → P → P} (R : True.Footed C.𝓖 X turn) {H Z W : P → ℝ} {D : Set (P → ℝ)} {K : ℝ} {N : ℕ}
  {b : Scales.Band P} {g : J → P → ℝ}

def Sequence.drop (E : Sequence X H Z W D K) (j : ℕ) : Sequence X H Z W D K :=
  ⟨(E.n <| · + j), (E.h <| · + j), (E.Y <| · + j), (E.E <| · + j), E.ω, fun _ => le_self_add.trans (E.late _), (E.eq <| · + j), (E.big <| · + j), E.lim, (E.fine <| · + j),
    (E.modulus <| · + j)⟩

theorem Sequence.le_pow (E : Sequence X H Z W D K) (i : ℕ) : (i : ℝ) ≤ 4 ^ E.n i := mod_cast (E.late i).trans (Nat.lt_pow_self (by simp)).le

theorem Sequence.tendsto (E : Sequence X H Z W D K) : Tendsto (fun i => (4 : ℝ) ^ E.n i) atTop atTop := tendsto_atTop_mono E.le_pow tendsto_natCast_atTop_atTop

variable (H Z W D N b g) in
structure IsApt : Prop where
  nef : IsConvex H
  large : IsLarge H
  above : IsConvex (H - (2 : ℝ) • b.U) ∧ IsConvex (Z - b.Z)
  mem : Z ∈ R.map.base.cone
  cofinal : ∃ ν > (0 : ℝ), ν • R.size ≤ Z
  thin : 0 ≤ W ∧ (convex P).Dominates Z W
  slow : ∀ m ∈ D, 0 ≤ m ∧ (convex P).Dominates H m
  base (j) : g j ∈ Set.Icc W Z ∧ Z - g j ∈ R.map.base.cone ∧ (convex P).Dominates ((N : ℝ)⁻¹ • Z) (g j)

theorem dominates_smul {U u : P → ℝ} {t : ℝ} (h : (convex P).Dominates U u) (z : 0 ≤ t) : (convex P).Dominates (t • U) (t • u) :=
  ⟨smul_add t U u ▸ (convex P).Convex.smul_mem z h.1, smul_sub t U u ▸ (convex P).Convex.smul_mem z h.2⟩

namespace IsApt
variable {R} (h : IsApt R H Z W D N b g) (E : Sequence X H Z W D K)
include h

theorem nonneg : 0 ≤ Z := (R.mem_cone.1 h.mem).2

theorem convex_base (i) : IsConvex ((4 ^ E.n i : ℝ) • Z) := Divisors.smul_mem (by positivity) (R.map.base.convex h.mem)

theorem isLarge (i) : IsLarge (E.h i).1 :=
  h.large.imp fun _ k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left (E.eq i ▸ le_add_of_nonneg_right (smul_nonneg (by positivity) h.nonneg)) k.1.le)⟩

theorem mem_deg (i) : H ∈ Deg (E.h i) := ⟨1, ((h.nef.add h.nef).add (h.convex_base E i)).congr fun _ => by simp [E.eq]; ring, (h.convex_base E i).congr fun _ => by simp [E.eq]⟩

theorem areSmall (i) : Transport.AreSmall X.self (insert ((4 ^ E.n i : ℝ) • W) D) ((convex P).polar (E.h i)) := by
  have key {u} (k : (convex P).Dominates (E.h i).1 u) : ∃ g : Deg (E.h i), g.1 = u ∧ Transport.Dom (X.self.all.rich (E.h i)) ((convex P).polar (E.h i)) g :=
    ⟨⟨u, 1, by rwa [one_smul]⟩, rfl, k.1, k.2⟩
  exact Set.forall_mem_insert.2 ⟨⟨smul_nonneg (by positivity) h.thin.1, key ((dominates_smul h.thin.2 (by positivity)).mono (by rw [E.eq, add_sub_cancel_right]; exact h.nef))⟩,
    fun m k => (h.slow m k).imp_right fun k => key (k.mono (by rw [E.eq, add_sub_cancel_left]; exact h.convex_base E i))⟩

theorem deep : Tendsto (fun i => (⟨(4 ^ E.n i : ℝ) • Z, R.map.base.cone.smul_mem (by positivity) h.mem⟩ : R.map.base.cone)) atTop R.map.base.deep := tendsto_atTop.2 fun u => by
  obtain ⟨⟨ν, pos, le⟩, M, k⟩ := And.intro h.cofinal (R.mem_cone.1 u.2).1.exists_le
  exact ((E.tendsto.atTop_mul_const pos).eventually_ge_atTop M).mono fun i l =>
    k.trans ((smul_le_smul_of_nonneg_right l R.size_nonneg).trans ((mul_smul ..).trans_le (smul_le_smul_of_nonneg_left le (by positivity))))

def killer (i) (j : J) : Deg (E.h i) := ⟨(4 ^ E.n i : ℝ) • g j, (N : ℝ)⁻¹, (dominates_smul (h.base j).2.2 (by positivity)).mono
  ((h.nef.const_mul (c := (N : ℝ)⁻¹) (by positivity)).congr fun _ => by simp [E.eq]; ring)⟩

abbrev scales (T : ∀ i, PartialClassEmbedding.Test (X.self.all.axes (E.h i))) (plain : ∀ i, (T i).IsPlain ∧ (T i).γ = (convex P).polar (E.h i)) : Diagonal.Scales J R.map.base H (atTop (α := ℕ)) :=
  ⟨_, E.h, E.eq, h.deep E, fun _ => smul_nonneg (by positivity) h.nonneg, T, plain, h.killer E⟩

theorem small (T plain i j) : letI S := h.scales E T plain
    0 ≤ (S.g i j).1 ∧ (S.g i j).1 ≤ S.E i ∧ (S.E i).1 - S.g i j ∈ R.map.base.cone ∧ (convex P).Dominates ((N : ℝ)⁻¹ • (S.E i).1) (S.g i j) :=
  have z : (0 : ℝ) ≤ 4 ^ E.n i := by positivity
  ⟨smul_nonneg z (h.thin.1.trans (h.base j).1.1), smul_le_smul_of_nonneg_left (h.base j).1.2 z, smul_sub (4 ^ E.n i : ℝ) Z (g j) ▸ R.map.base.cone.smul_mem z (h.base j).2.1,
    smul_comm (4 ^ E.n i : ℝ) (N : ℝ)⁻¹ Z ▸ dominates_smul (h.base j).2.2 z⟩

structure TestCoverData (k : List (Scales.LinePolynomialData d b)) (M a δ : ℝ) (m η size : ℝ≥0) (ω : ℝ → ℝ) where
  π : ℕ → Tests.Poly P
  B : ℝ
  T (i : ℕ) : PartialClassEmbedding.Test (X.self.all.axes (E.h i))
  r : ℕ → ℝ
  pos (i) : 0 < r i
  rel (i : ℕ) : Deg (E.h i) → (Native.free (E.Y i) (pos i)).Sub
  L (i : ℕ) : (Native.free (E.Y i) (pos i)).Limit
  late : 1 ≤ B ∧ ∀ i, 2 * B ≤ 4 ^ E.n i
  computes (i) : Scales.Computes (T i) (((4 ^ E.n i) ^ k.length / M) • π ⌈(4 : ℝ) ^ E.n i⌉₊)
  approximates (i) : Scales.Approximates k π M a B id (E.h i)
  steady : ∀ ε > 0, ∃ U ∈ 𝓝 1, (h.scales E T fun i => ⟨(computes i).plain, (computes i).γ⟩).IsSteady (R.cell U) ε 2 (a / M)
  keeps (i Γ) : (Native.free (E.Y i) (pos i)).Full Γ → Grand.ParametrisedFamilies.gauge _ Γ ⊥ ≠ ⊤ → (L i).Keeps Γ
  slow (i) : ∀ u ∈ D, ∀ a : Deg (E.h i), Free.rows (E.Y i) (pos i) (↑(a + (1 : ℝ) • (convex P).polar (E.h i)) - u) ≤ rel i a
  thin (i) : ∀ x ∈ Set.Ioc (0 : ℝ) 1, letI p := (convex P).polar (E.h i); letI Γ (t : ℝ) := Free.rows (E.Y i) (pos i) ↑(t • p + (1 : ℝ) • p)
    Grand.ParametrisedFamilies.gauge _ (Γ (3 * d)) (rel i ((3 * d : ℝ) • p) ⊔ Γ (3 * d - x)) ≤ .ofReal (ω x) + η
  quotient (i) : letI p := (convex P).polar (E.h i)
    (Native.free (E.Y i) (pos i)).Quotient (T i) ((h.scales E T fun i => ⟨(computes i).plain, (computes i).γ⟩).g i) N δ m η size
      (fun D => Free.rows (E.Y i) (pos i) ↑(D + (1 : ℝ) • p)) (rel i) (∑ a ∈ (T i).t.support, (T i).t a * (E.E i).obj.chi (a + (3 * d + 1 + 1 : ℝ) • p))

end IsApt

variable (X) in
set_option maxHeartbeats 800000 in
theorem exists_averaging_hypotheses₂ (N : ℕ) : ∃ size > (0 : ℝ≥0), ∀ᶠ K : ℝ in atTop, ∀ (R : True.Footed C.𝓖 X turn) {b : Scales.Band P} {k : List (Scales.LinePolynomialData d b)}, R.Comes b.Z →
    (∀ x ∈ k, x.HasPolynomialApproximation (small turn)) → ∃ M ≥ (1 : ℝ), ∃ G : (convex P).Convex, ∀ a₀ > 0, ∃ a ∈ Set.Ioc 0 a₀, ∃ j, ∀ {J : Type} {H : (convex P).Convex} {Z W D} {g : J → _}
      (h : IsApt R H.1 Z W D N b g) (E : Sequence X H.1 Z W D K), G.1 ∈ Deg H → ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
        ∀ η > 0, ∃ m, ∃ δ ∈ Set.Ioc 0 1, Nonempty (h.TestCoverData (E.drop j) k M a δ m η size ω) := by
  have := Divisors.nonempty P
  refine (exists_fine_covered X N le_rfl).imp fun size => .imp_right fun all => all.mono fun K cover R b k base settles => ?_
  obtain ⟨M, one, steady⟩ := exists_steady R base settles
  refine ⟨M, one, steady.exists.imp fun G steady a₀ pos => ?_⟩
  obtain ⟨a, mem, π, B, B1, steady⟩ := steady a₀ pos
  obtain ⟨j, far⟩ := exists_nat_ge (2 * B)
  refine ⟨a, mem, j, fun {J H Z W D g} h E dom => ?_⟩
  have late (i) : 2 * B ≤ 4 ^ (E.drop j).n i := far.trans ((Nat.cast_le.2 le_add_self).trans (E.le_pow _))
  generalize E.drop j = E at late ⊢
  refine (cover E.lim 1).imp fun ω => .imp_right fun cover η pη => ?_
  obtain ⟨m, δ, narrow, cover⟩ := cover η pη
  let u (i) : R.map.base.cone := ⟨(4 ^ E.n i : ℝ) • Z, R.map.base.cone.smul_mem (by positivity) h.mem⟩
  obtain ⟨T, plain, good, steady⟩ := steady (l := atTop) (E := u) E.eq (h.deep E) (fun _ => smul_nonneg (by positivity) h.nonneg) (h.killer E) h.nef h.large.nonneg E.tendsto fun i =>
    ⟨h.isLarge E i, ((Model.Hom.refl X).isPull.deg (H := H) (h.mem_deg E i) ⟨_, dom⟩).2, by linarith [late i], (h.above.1.add (h.convex_base E i)).congr fun _ => by simp [E.eq]; ring,
      (h.nef.add (h.above.2.const_mul (c := 4 ^ E.n i) (by positivity))).congr fun _ => by simp [E.eq]; ring⟩
  choose r pos rel thin quotient using fun i => cover (E.E i) (g := Sum.elim (h.killer E i) fun z : {z : Deg (E.h i) // z.1 ∈ D} => z.1) (E.big i) (h.isLarge E i) (plain i) (E.fine i)
    (E.modulus i) (h.areSmall E i) <| Sum.forall.2 ⟨fun j => (h.areSmall E i _ (.inl rfl)).2.imp fun z e =>
      ⟨.inl e.1, e.1.trans_le (smul_le_smul_of_nonneg_left (h.base j).1.1 (by positivity))⟩, fun z => ⟨z.1, .inr z.2, le_rfl⟩⟩
  choose L keeps _ using fun i => (Native.free (E.Y i) (pos i)).exists_limit
  exact ⟨m, δ, narrow, ⟨π, B, T, r, pos, rel, L, ⟨B1, late⟩, (good · |>.1), (good · |>.2), steady id tendsto_id, keeps, fun i u k => by
    obtain ⟨z, rfl, -⟩ := (h.areSmall E i u (.inr k)).2
    exact fun a => (congrArg (Free.rows _ _) (add_sub_right_comm ..)).trans_le ((quotient i).kills (.inr ⟨z, k⟩) a),
    thin, fun i => ⟨(quotient i).tame, (quotient i).le, fun j => (quotient i).kills (.inl j), by simpa only [mul_one size] using (quotient i).size⟩⟩⟩

end Short
end FormsAsCovers.Summit.Far
