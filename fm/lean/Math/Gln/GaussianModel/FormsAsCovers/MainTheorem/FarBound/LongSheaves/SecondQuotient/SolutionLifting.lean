import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.DivisorTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.LiftedSolutions

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing
open Subquotient₃ (ScaledKernel)
open Seeds (raise)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I J : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {D D' E F H U : P → ℝ} {l : Filter I} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β β' : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {κ' : Diagonal.Kernel B wide β' F₀} {t t' : ℝ} {f : ScaledKernel κ t}

omit [NeZero d] in
theorem IsSpanned.finite {R V : Type} [Ring R] [AddCommGroup V] [Module R V] {G : Gauge R} {ρ W} (k : IsSpanned (X := X) (R := R) (V := V) ρ W) (large : IsLarge U)
    (fin : G (W U) ⊥ ≠ ∞) (cv : IsConvex D) (pos : 0 ≤ D) : G (W D) ⊥ ≠ ∞ := by
  obtain ⟨s, -, le⟩ := k.exists_generators Wild.Base.convex_zero cv pos large
  rw [zero_add, zero_add] at le
  exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => fin) ((G.mono_left le).trans ((G.finsetSup_le ..).trans
    (Finset.sum_le_sum fun _ _ => (G.map_bot ..).trans_le (G.anti_right bot_le))))

section
variable {A : MatrixSequenceModule X} {Z : A.Sub}

variable (f Z) in
def IsFinite : Prop := ∀ ⦃D⦄, IsConvex D → 𝔤 (cover f A D Z) ⊥ ≠ ∞

omit [NeZero d] in
theorem IsFinite.lattice (fin : IsFinite f Z) (t0 : 0 ≤ t) (cv : IsConvex D) (h) : (native f A).Lattice fun a : Deg h => cover f A (D + t • a.1) Z where
  maps a b _ m := cover_keeps f (PartialClassEmbedding.fn_mem m) (le_of_eq (by change t • (b.1 - a.1) + _ = _; module))
  finite a := by
    obtain ⟨_, c, le⟩ := Summit.Model.exists_convex_ge a
    exact ne_top_of_le_ne_top (fin (isConvex_add₂ cv (isConvex_smul c t))) (Gauge.mono_left _ (cover_mono f (add_le_add_right (smul_le_smul_of_nonneg_left le t0) _) le_rfl))

variable (L : (native f A).Limit)

theorem IsFinite.wide_le (fin : IsFinite f Z) (t0 : 0 ≤ t) (x : IsConvex D) (y : IsConvex E) (z : IsConvex U) (large : IsLarge U) :
    𝔤 (L.hull (cover f A D Z) E) (L.lim (cover f A (D + t • (E + U)) Z)) = 0 := by
  obtain ⟨G, above, pos⟩ := exists_effective y
  let h : (convex P).Convex := ⟨E + G + U, isConvex_add₂ (isConvex_add₂ y above) z⟩
  let a : Deg h := ⟨E, 1, by rw [one_smul]; constructor <;> first | exact isConvex_add₂ h.2 y | exact isConvex_congr (isConvex_add₂ above z) (by simp only [h]; module)⟩
  obtain ⟨c, le, p⟩ := ((large.eventually_le h.2).and (eventually_gt_atTop 0)).exists
  refine (Gauge.le_closure_iff _).1 ((L.hull_mono (cover_mono f (by simp) le_rfl)).trans ((L.hull_le (large.isBig h.2 (le_add_of_nonneg_left pos)) (fin.lattice t0 x h) 0 a (inv_pos.2 p)).trans
    (Gauge.closure_mono _ (L.mono (cover_mono f (add_le_add_right (smul_le_smul_of_nonneg_left ?_ t0) _) le_rfl)))))
  exact (add_le_add_right ((inv_smul_le_iff_of_pos p).2 le) (E + 0)).trans_eq (by module)

theorem IsFinite.hull_le (fin : IsFinite f Z) (t0 : 0 ≤ t) (x : IsConvex D) (y : IsConvex E) (z : IsConvex U) (_ : 0 ≤ E) (large : IsLarge U) :
    𝔤 (L.hull (cover f A D Z) E) (L.lim (cover f A (D + t • (E + U)) Z)) = 0 := fin.wide_le L t0 x y z large

end

scoped instance {A : Native X} (L : A.Limit) : Module L.R (ScaledKernel.Space L.host f) := L.module

scoped instance {A : Native X} (L : A.Limit) : SMulCommClass κ.S.Φ L.R (ScaledKernel.Space L.host f) := ⟨fun s => (L.host.y (f.ψ s)).map_smul⟩

variable {A : I → MatrixSequenceModule X} {Z : ∀ i, (A i).Sub} (L : ∀ i, (native f (A i)).Limit)

variable (f l H Z) in
structure IsBaseLattice : Prop where
  pos : 0 < t
  convex : IsConvex H
  large : IsLarge H
  shares : Shares B κ.S
  nonneg {E : P → ℝ} : E ∈ B.cone → 0 ≤ E
  full (i : I) : (A i).Full (Z i)
  deep : IsDeepInProduct l f Z

namespace IsBaseLattice
variable (k : IsBaseLattice H l f Z)
include k

theorem finite : ∀ᶠ i in l, IsFinite f (Z i) := (k.deep.finite κ.free (isConvex_smul k.convex t k.pos.le)).mono fun i fin D cv => by
  obtain ⟨c, le, p⟩ := (((large_smul k.pos k.large).eventually_le cv).and (eventually_ge_atTop 0)).exists
  exact ne_top_of_le_ne_top ((spanned_cover f (Z i) k.pos.le).finite k.large fin (isConvex_smul k.convex c) (smul_nonneg p k.large.nonneg))
    (Gauge.mono_left _ (cover_mono f (le.trans (smul_comm ..).le) le_rfl))

theorem tendsToZero_hull (room : HasRoom D H) (m : E ∈ B.cone) : TendsToZero l fun i => 𝔤 ((L i).hull (cover f (A i) D (Z i)) E) ((L i).lim (cover f (A i) D (Z i))) :=
  ENNReal.tendsto_nhds_zero.2 fun ε pos => by
    obtain ⟨θ, small, p, -⟩ := ((k.deep.eventually_gap k.convex k.large room k.shares k.full pos).and (room.eventually k.convex)).exists
    filter_upwards [small _ (B.cone.smul_mem k.pos.le m) (smul_nonneg k.pos.le (k.nonneg m)), k.finite] with i le fin
    grw [Gauge.triangle, fin.hull_le (L i) k.pos.le (room.convex k.convex) (B.convex m) (isConvex_smul k.convex _ (div_pos p k.pos).le) (k.nonneg m) (large_smul (div_pos p k.pos) k.large), zero_add, (L i).gauge]
    exact (Gauge.mono _ (cover_mono f (by rw [smul_add, smul_smul, mul_div_cancel₀ _ k.pos.ne', add_assoc, add_comm (t • E)]) le_rfl)
      (cover_mono f (sub_le_self _ (smul_nonneg p.le k.large.nonneg)) le_rfl)).trans le

omit [NeZero d] in
theorem bounded (cv : IsConvex D) : ∃ m : ℝ≥0, ∀ᶠ i in l, 𝔤 (cover f (A i) D (Z i)) ⊥ ≤ m := by
  obtain ⟨m, bound⟩ := k.deep.bounded
  refine ⟨(Rk (κ.S.gen D) ⊥).toNNReal * m + 1, ?_⟩
  filter_upwards [bound, Below.iff.1 (k.deep.below κ.free cv) 1 one_pos] with i a b
  push_cast [ENNReal.coe_toNNReal (κ.free.finite cv)]; exact b.trans (add_le_add_left (mul_le_mul_right a _) _)

theorem limit_isDeepInProduct [B.deep.NeBot] {𝔅} (spans : B.Spans 𝔅 wide) (f' : ScaledKernel κ' t') (room : HasRoom D H) :
    IsDeepInProduct (A := (L · |>.host)) l f' fun i => (L i).lim (cover f (A i) D (Z i)) := by
  refine ⟨fun i => f'.full ((L i).full (full_cover f)), (k.bounded (room.convex k.convex)).imp fun _ h => h.mono fun i => ((L i).gauge_bot _).trans, fun E => ?_⟩
  obtain ⟨n, maps⟩ := f'.flows.wide E
  obtain ⟨G, each⟩ := (spans.wide n 1 one_pos).exists
  exact (k.tendsToZero_hull L room (B.cone.smul_mem zero_le_one G.2)).mono fun i => Gauge.mono_left _ (iSup₂_le fun s m => Submodule.map_le_iff_le_comap.2 fun _ =>
    LatticeTranslates.mem_spanned ((each _ (maps m)).mem (fun _ => spans.exact) (B.convex G.2) zero_le_one))

variable [∀ i, LosProperty (L i)]

theorem tendsToZero_pure [Fintype J] (cv : IsConvex D) {E : J → P → ℝ} (each : ∀ j, IsConvex (E j)) (x : I → J → X.self.flat.Fn) :
    letI T i := (L i).lim (cover f (A i) D (Z i)); letI Y i V := images ((L i).w <| x i ·) fun j => (L i).lim (cover f (A i) (E j) V)
    TendsToZero l (fun i => 𝔤 (Y i (Z i)) (T i)) → TendsToZero l fun i => 𝔤 (T i ⊓ Y i ⊤) (Y i (Z i)) := fun into => ENNReal.tendsto_nhds_zero.2 fun ε pos => by
  have half := ENNReal.half_pos pos.ne'; have quarter := ENNReal.half_pos half.ne'
  filter_upwards [Tendsto.eventually_le_const half into, k.finite, k.deep.bounded.choose_spec, Below.iff.1 (k.deep.below κ.free cv) _ quarter] with i a fin top size
  exact ((isPure f (k.full i) (ne_top_of_le_ne_top ENNReal.coe_ne_top top) cv quarter.ne' size E).limit (L i) (fin cv) (fun j => fin (each j)) (fun _ => cover_mono f le_rfl le_top) (x i)).trans
    ((add_le_add a (ENNReal.add_halves _).le).trans (ENNReal.add_halves _).le)

variable {P₀ ι α K Ψ : Type} [Divisors P₀] [Nonempty P₀] [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {d₀ n : ℕ} {X₀ : Summit.Model P₀ d₀} {H₀ : (Summit.convex P₀).Convex}
  [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] {Λ : Degrees K Ψ} {π : Lined ι X₀ X} {δ : π.link.Lowering κ'.S Λ} {list : Option α → Subquotient₃.Terms X₀ X} {g : Deg H₀}
  (s : Subquotient₃.Script list δ n g H) {f' : ScaledKernel κ' t'} (based : Subquotient₃.IsWide δ f')
include based

omit [∀ i, LosProperty (L i)] in
theorem tendsToZero_word (room : HasRoom D H) : letI T i := (L i).lim (cover f (A i) D (Z i)); TendsToZero l fun i => 𝔤 (show (L i).host.Sub from s.span (f'.scene (L i).host) (T i)) (T i) := by
  refine Degrees.IsDeep.tendsto (B := Λ) (G := fun _ => 𝔤) (φ := fun i => s.b.base (f'.scene (L i).host)) ⟨fun i c _ v m => ?_,
    (k.bounded (room.convex k.convex)).imp fun _ h => h.mono fun i => ((L i).gauge_bot _).trans, fun c => ?_⟩ s.b.frame.isRing.tame
  · exact f'.full ((L i).full (full_cover f)) _ ((map_smul (emb K Ψ) s.b.g⁻¹ c ▸ δ.consts (s.b.g⁻¹ • c) :)) v m
  obtain ⟨G, mem⟩ := based c
  exact (k.tendsToZero_hull L room G.2).mono fun i => Gauge.mono_left _ (iSup₂_le fun x m => Submodule.map_le_iff_le_comap.2 fun _ => LatticeTranslates.mem_spanned (mem _ (Λ.copy s.b.g⁻¹ m)))

theorem fades_unlifted (t0 : 0 < t') (a0 : 0 ≤ s.a) {θ : ℝ} (θ0 : 0 < θ) {E : Option α → P → ℝ} (room : HasRoom D H) (low : ∀ o, HasRoom (E o) H ∧ E o + t • (s.a / t' + θ) • H ≤ D)
    {Y : ∀ i, Subquotient₃.Block α → (L i).host.Sub} {Y' V : ∀ i, (L i).host.Sub} (r) : letI W i (Y) : (L i).host.Sub := s.span (f'.scene (L i).host) Y
    letI T i D Z := (L i).lim (cover f (A i) D Z)
    (∀ o, TendsToZero l fun i => 𝔤 (W i (Y i (o.elim .main .rel))) (T i (E o) ⊤)) → (∀ o, TendsToZero l fun i => 𝔤 (T i (E o) (Z i)) (o.elim (V i) (Y i <| .rel ·))) →
    TendsToZero l (fun i => 𝔤 (W i (Y' i)) (T i D (Z i))) → TendsToZero l fun i => s.unlifted (f'.scene (L i).host) (Y i) (Y' i) (V i) r := fun big small top => by
  let 𝓢 i := f'.scene (L i).host; let twist (o : Option α) : Fin 6 := o.elim 0 fun _ => 1
  have linear i o : (s.b.poly (𝓢 i) (twist o, r) (2, r) (s.lists (s.rel o)) : Module.End (L i).R (L i).N) ∈ (L i).w.range :=
    list_sum_mem (S := (L i).w.range) (List.forall_mem_map.2 fun _ _ => mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
  choose x eq using linear
  have cv o := (low o).1.convex k.convex
  have pure := k.tendsToZero_pure L (room.convex k.convex) cv x <| (k.tendsToZero_word L s based room).of_le <| by
    filter_upwards [k.finite, eventually_all.2 fun o => (k.tendsToZero_word L s based (low o).1).eventually_ne ENNReal.zero_ne_top] with i fin near
    refine Gauge.mono_left _ (iSup_le fun o => ?_)
    have null := fin.hull_le (L i) k.pos.le (cv o) (isConvex_smul k.convex (s.a / t')) (isConvex_smul k.convex θ) (smul_nonneg (by positivity) k.large.nonneg) (large_smul θ0 k.large)
    rw [← add_smul] at null; dsimp only; rw [eq]
    refine (Submodule.map_mono le_word).trans ((s.map_word (𝓢 i) (u := twist o) (Z := (L i).hull (cover f (A i) (E o) (Z i)) ((s.a / t') • H)) (by cases o <;> simp [twist]) r _
      (f'.full ((L i).full (full_cover f))) (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨near o, ne_top_of_le_ne_top (fin (cv o)) ((L i).gauge_bot _)⟩) (Gauge.triangle ..))
      (f'.times_le (A := (L i).host) fun z m v w => ?_)).trans (Subquotient₃.word_le_of_null (nonpos_iff_eq_zero.1 ((Gauge.anti_right _ ((L i).mono (cover_mono f (low o).2 le_rfl))).trans null.le))))
    have mem : z ∈ secs X ((s.a / t') • H) := f'.flows.secs.1 (by rwa [smul_smul, mul_div_cancel₀ _ t0.ne'])
    exact LatticeTranslates.spanned_mono (zero_add _).le ((isHull (L i) _ 0 Wild.Base.convex_zero).keeps mem (zero_add _).le (by simpa using LatticeTranslates.mem_spanned (X.self.wide.one (add_zero 0).ge) w))
  refine (((top.add (TendsToZero.sum (s := .univ) fun o _ => big o)).add (pure.add (TendsToZero.sum (s := .univ) fun o _ => small o)))).mono fun i => ?_
  refine (lifts_le ..).trans (le_trans (Gauge.mono _ (inf_le_inf_left _ ?_) ?_) ((Gauge.triangle 𝔤 ..).trans (add_le_add ((Gauge.inf_inf ..).trans
    (add_le_add_right (gauge_images 𝔤 ((L i).w <| x i ·)) _)) ((Gauge.triangle ..).trans (add_le_add_right (gauge_images 𝔤 ((L i).w <| x i ·)) _))))) <;> simp only [images, eq, iSup_option, s.eq.1]
  exacts [le_rfl, sup_le_sup (Submodule.map_mono le_word) (iSup_mono fun _ => Submodule.map_mono le_word)]

end IsBaseLattice
end FormsAsCovers.Summit.Far.Second
