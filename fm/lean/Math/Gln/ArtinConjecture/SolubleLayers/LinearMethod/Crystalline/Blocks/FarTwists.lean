import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.RegularSections
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineBlocks
open Blk Chars
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (F : S.Frames) {χ χ₀ : S.X} {b : S.β} {P : BallNeighbourhood χ₀} {Γ : Type}

theorem bd_mul {x y : ℕ → C} (a : Crys.Bd x) (b : Crys.Bd y) : Crys.Bd fun n => x n * y n := (a.mul b).congr_right fun _ => mul_one _

inductive SpannedOnBall (P : BallNeighbourhood χ₀) (Z : S.X → Submodule A (Γ → A)) : (ℕ → Γ → C) → Prop
  | sec {w} : P.Sec Z w → SpannedOnBall P Z fun n => red C (w (S.seq χ₀ n))
  | add {k l} : SpannedOnBall P Z k → SpannedOnBall P Z l → SpannedOnBall P Z fun n => k n + l n
  | smul {k} {c : ℕ → C} : SpannedOnBall P Z k → Crys.Bd c → SpannedOnBall P Z fun n => c n • k n
  | congr {k l} : SpannedOnBall P Z k → (∀ᶠ n in atTop, l n = k n) → SpannedOnBall P Z l

variable {Z : S.X → Submodule A (Γ → A)}

theorem SpannedOnBall.zero : SpannedOnBall P Z fun _ => 0 := (sec .zero).congr (by simp)

theorem SpannedOnBall.sum {J : Type} (s : Finset J) {k : J → _} (h : ∀ j ∈ s, SpannedOnBall P Z (k j)) : SpannedOnBall P Z fun n => ∑ j ∈ s, k j n := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction k _ (fun _ _ => add) zero h

theorem SpannedOnBall.spanned {k} (h : SpannedOnBall P Z k) : S.Spanned Z χ₀ k := by
  use P
  induction h with
  | sec h => exact ⟨1, _, fun _ _ => 1, fun _ => h, fun _ => Asymptotics.isBigO_refl _ _, by simp⟩
  | add _ _ x y =>
    obtain ⟨⟨_, w, c, a, b, e⟩, _, w', c', a', b', e'⟩ := And.intro x y
    exact ⟨_, Fin.append w w', Fin.append c c', Fin.addCases (by simpa) (by simpa), Fin.addCases (by simpa only [Fin.append_left])
      (by simpa only [Fin.append_right]), (e.and e').mono fun _ e => by simp [e, Fin.sum_univ_add]⟩
  | smul _ h x =>
    obtain ⟨_, w, c, a, b, e⟩ := x
    exact ⟨_, w, _, a, fun l => bd_mul h (b l), e.mono fun _ e => by simp [e, Finset.smul_sum, mul_smul]⟩
  | congr _ h x => exact let ⟨_, w, c, a, b, e⟩ := x; ⟨_, w, c, a, b, EventuallyEq.trans h e⟩

theorem bd_form (cl : χ₀ ∈ S.clean) (B : S.Basis b χ₀) (L : ∀ n, H (S.gal b (S.seq χ₀ n)) →ₗ[A] A)
    (h : ∀ s : ∀ χ, H (S.gal b χ), IsSec (monomials S.G C) P.U s → Crys.Bd fun n => IsJet.r (C := C) (L n (s _)))
    (x : ∀ n, H (S.gal b (S.seq χ₀ n))) (bd : ∀ g, Crys.Bd fun n => red C (rep b _ (x n)) g) : Crys.Bd fun n => IsJet.r (C := C) (L n (x n)) := by
  choose f a ne mem sec using fun l => exists_sec (B.sec P l) fun _ => le_rfl
  have t l := Site.tendsto_approx P (a l)
  refine EventuallyEq.trans_isBigO ?_ (Asymptotics.IsBigO.sum (s := .univ) fun l _ =>
    bd_mul (bd (B.g l)) (bd_mul (((t l).inv₀ (ne l)).isBigO_one C) (h _ (sec l))))
  filter_upwards [Site.tendsto_seq_zar P (B.span P), Site.seq_mem P, eventually_all.2 fun l => (t l).eventually_ne (ne l), Site.seq_gen cl] with n sp m z g
  have : x n = ∑ l, rep b _ (x n) (B.g l) • algebraMap C A (f l (S.seq χ₀ n))⁻¹ • S.cls b (S.seq χ₀ n) (f l (S.seq χ₀ n) • B.κ l (S.seq χ₀ n)) :=
    rep_injective g.1 ((sp _ (rep_mem _)).trans (by simp only [map_sum, LinearMap.map_smul, rep_cls g.1 (mem _ _ m), algebraMap_smul, inv_smul_smul₀ (z _)]))
  conv_lhs => rw [this]
  simp only [map_sum, LinearMap.map_smul, smul_eq_mul, map_mul, AlgHom.commutes, Finset.sum_apply]; rfl

section
variable {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  {ev : ℕ → R →+* A} {γ : (S.K b.1)ˣ →ₜ* Rˣ} (cl : χ₀ ∈ S.clean) (sp : ∀ n, Spec (ev n) γ (S.gal b (S.seq χ₀ n)))
  (bd : ∀ a, Crys.Bd fun n => IsJet.r (C := C) (ev n a)) (mem : ∀ n, S.seq χ₀ n ∈ P.U) {T : Fn p A (monomials S.G C) P.U}
  {η : (S.K b.1)ˣ →ₜ* T.Rˣ} (u : T.IsUniversalCharacter₂ η (S.gal b)) {f : T.R →+* R} (hf : Spec f η γ) (lin : IsLin p f) (comp : ∀ n t, ev n (f t) = T.ev (S.seq χ₀ n) t)
  (o : AvoidsH2Collisions (γ * BlockBundleRank.X R (S.gap b ·)))
include cl sp bd mem u hf lin comp o

theorem sp_red_of_mem_img {y} (h : y ∈ img (F.F b.1) γ (S.gap b)) : SpannedOnBall P (F.blocks.hi b) fun n => red C (rep b _ ((sp n).map y)) := by
  have sh := up γ (S.gap b)
  generalize γ * _ = γ' at sh o
  obtain ⟨x, rfl⟩ := (mem_img _ sh).1 h
  clear h
  obtain ⟨η', e⟩ := BlockBundleRank.exists_up η (S.gap b)
  have hf' : Spec f η' γ' := ⟨hf.hom, fun x => by rw [e, sh, map_mul, lin, hf.eq]⟩
  have u' : T.IsUniversalCharacter₂ η' (twist (S.δ b) (onUnits (S.π b.1))) := fun χ m => ⟨T.isHom χ, fun x => by rw [e, S.shift, map_mul, T.lin, (u χ m).eq]⟩
  induction (hf'.span_eq_top S.odd lin o).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x m =>
    obtain ⟨x, rfl⟩ := m
    obtain ⟨s, hs, q⟩ := u'.exists_sec x
    refine (SpannedOnBall.sec (sec_hi F cl hs)).congr (.of_forall fun n => ?_)
    rw [← Frame.map_shift _ hf hf' lin e, (sp n).map_map hf (u _ (mem n)) (comp n), Frame.map_shift _ _ (u' _ (mem n)) (T.lin _) e (S.shift b _), q _ (mem n)]
  | zero => simpa only [LinearMap.map_zero] using SpannedOnBall.zero
  | add _ _ _ _ a b => simpa only [LinearMap.map_add] using a.add b
  | smul r _ _ a => simpa only [LinearMap.map_smulₛₗ, red_smul, RingHom.id_apply] using a.smul (bd r)

theorem far_of (B : S.Basis b χ₀) (near : Near (F.B b.1).c γ) {s j} (ne : wp b j χ₀ ≠ 0)
    (im : ∀ σ ∈ cmType (S.K b.1) s, wtPoly γ j • (F.B b.1).h γ σ ∈ img (F.F b.1) γ (S.gap b))
    (k : ℕ → S.H b.1 → C) (hk : ∀ g, Crys.Bd (k · g)) (half : ∀ᶠ n in atTop, k n ∈ bar C (F.blocks.half s b (S.seq χ₀ n))) :
    S.Spanned (F.blocks.hi b) χ₀ k := by
  classical
  have l n : IsLin p (ev n) := fun a => by rw [← lin, comp, T.lin]
  choose e he using fun n => (F.B b.1).basis (near.map (η := S.gal b (S.seq χ₀ n)) (sp n).hom.cont fun x _ => (sp n).eq x)
  have mp n σ : (sp n).map ((F.B b.1).h γ σ) = e n σ := by rw [he, (F.B b.1).map_h _ near]
  obtain ⟨a, ha⟩ := Filter.skolem.1 (show ∀ᶠ n in atTop, ∃ a : Emb p (S.K b.1) → A, k n = red C (rep b _ (∑ σ ∈ cmType (S.K b.1) s, a σ • e n σ)) by
    filter_upwards [half, Site.seq_gen cl] with n ⟨w, m, q⟩ g
    obtain ⟨z, m', rfl⟩ := (half_eq F g.1 s).le m
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' A).1 m'
    exact ⟨a, by rw [he]; exact q.symm⟩)
  refine ((SpannedOnBall.sum (P := P) (cmType (S.K b.1) s) fun σ m => SpannedOnBall.smul (c := fun n => IsJet.r (a n σ)) (k := fun n => red C (rep b _ (e n σ))) ?_ ?_).congr
    (by simpa only [map_sum, LinearMap.map_smul, red_smul] using ha)).spanned
  · have t := Site.tendsto_approx P (hol_wp b j _ P.aff)
    refine ((sp_red_of_mem_img F cl sp bd mem u hf lin comp o (im σ m)).smul ((t.inv₀ ne).isBigO_one C)).congr ((t.eventually_ne ne).mono fun n z => ?_)
    rw [(sp n).map.map_smulₛₗ, mp, map_wtPoly (sp n) (l n), wtPoly_gal, LinearMap.map_smul, red_smul, AlgHom.commutes]
    exact (inv_smul_smul₀ z _).symm
  refine (bd_form (P := P) cl B (fun n => (e n).coord σ) (fun t ht => ?_) (fun n => ∑ σ ∈ cmType (S.K b.1) s, a n σ • e n σ)
    fun g => (hk g).congr' (ha.mono fun _ e => congrFun e g) .rfl).congr_left fun n => congrArg _ (by simp [Finsupp.single_apply, m])
  obtain ⟨c, hc⟩ := u.exists_cls ht
  obtain ⟨E, hE⟩ := (F.B b.1).basis near
  obtain ⟨r, q⟩ := E.equivFun.symm.surjective (hf.map c)
  refine (bd (r σ)).congr_left fun n => congrArg _ ?_
  rw [← hc _ (mem n), ← (sp n).map_map hf _ (comp n), ← q]
  simp [hE, mp, Finsupp.single_apply]
end

theorem far_gen (b : S.β) (z : Roots p C) (χ : S.X) : ∃ᶠ N in atTop, ∀ χ₀, S.E.θ z N * χ = χ₀ → χ₀ ∈ S.clean → S.Basis b χ₀ →
    ∀ s, wp b (fun σ => if side σ = s then S.gap b σ else 0) χ₀ ≠ 0 → ∀ k : ℕ → S.H b.1 → C, (∀ g, Crys.Bd (k · g)) →
    (∀ᶠ n in atTop, k n ∈ bar C (F.blocks.half s b (S.seq χ₀ n))) → S.Spanned (F.blocks.hi b) χ₀ k := by
  obtain ⟨ξ, like, -⟩ := like_ψ b
  have P₀ : BallNeighbourhood S.eps := Classical.ofNonempty
  have ball (χ : S.X) : ∃ P : BallNeighbourhood χ, ∀ n, S.seq χ n ∈ P.U := (Site.exists_nbd_le_radius χ P₀.lt).imp fun P le n =>
    mul_mem_ball P.lt P.mem (pow_mem_ball P.lt (ball_mono le P₀.mem) _)
  have aff : Affinoid (.range fun n : ℕ => S.eps ^ p ^ n) := P₀.aff.mono (Set.range_subset_iff.2 fun _ => pow_mem_ball P₀.lt P₀.mem _)
  obtain ⟨R⟩ := Fn.nonempty p A aff.unif (Set.range_nonempty _)
  obtain ⟨γ, hγ⟩ : ∃ γ : _ →ₜ* R.Rˣ, ∀ (n : ℕ) x, R.ev (S.eps ^ p ^ n) (γ x) = S.gal b (S.eps ^ p ^ n) x :=
    let ⟨_, _, u⟩ := exists_univ R aff b; ⟨_, fun n => (u _ ⟨n, rfl⟩).eq⟩
  have L := isLocal b.1
  have lt : ‖tOf γ‖ < 1 := let ⟨P, m⟩ := ball ξ; (R.norm_le (Set.forall_mem_range.2 fun n => by
    rw [StrictBoundaryNorm.tOf_eq, map_sub, hγ, Site.gal, like.twist _ _ (norm_one StrictBoundaryNorm.gen_lt), map_one, ← map_one (algebraMap C A), ← map_sub, norm_algebraMap']
    exact m n _ trivial)).trans_lt P.lt
  refine (((L.level S.odd z γ lt (F.B b.1).c).frequently χ).and_eventually (((S.E.tendsto_θ_mul z χ).eventually (L.near (γ * BlockBundleRank.X R.R (S.gap b ·)) 2)).and
    (eventually_all.2 fun s => (L.cut S.odd z (ofChar (γ * BlockBundleRank.X R.R fun σ => (if side σ = s then 0 else S.gap b σ : ℕ)))).at χ))).mono ?_
  rintro N ⟨⟨even, lev⟩, near, cut⟩ χ₀ e cl B s ne
  rw [e] at lev near cut
  obtain ⟨δ, hδ⟩ : ∃ δ : (S.K b.1)ˣ →ₜ* R.Rˣ, ∀ x, (δ x : R.R) = (χ₀ (onUnits (S.π b.1) x) : C) • (γ x : R.R) :=
    ⟨twist γ (onUnits (S.π b.1)) χ₀, fun x => by rw [twist_apply, mul_comm, Algebra.smul_def]⟩
  have hδ' (κ : (S.K b.1)ˣ →ₜ* R.Rˣ) (x) : ((δ * κ) x : R.R) = (χ₀ (onUnits (S.π b.1) x) : C) • ((γ * κ) x : R.R) := by rw [BlockBundleRank.mul_val, BlockBundleRank.mul_val, hδ, smul_mul_assoc]
  replace lev := lev δ fun x _ => hδ x
  obtain ⟨m, rfl⟩ := even.two_dvd
  obtain ⟨c, span⟩ := (F.B b.1).span_far lev.1 lev.2
  have sp n : Spec (R.ev (S.eps ^ p ^ n)) δ (S.gal b (S.seq χ₀ n)) := ⟨R.isHom _, fun x => by
    simp only [hδ, Algebra.smul_def, map_mul, R.ev_const, hγ, Site.gal, twist_apply, Site.seq, Chars.mul_apply, Units.val_mul]; ring⟩
  obtain ⟨P, mem⟩ := ball χ₀
  obtain ⟨T⟩ := Fn.nonempty p A P.aff.unif ⟨_, P.mem⟩
  obtain ⟨_, -, u⟩ := exists_univ T P.aff b
  obtain ⟨f, cont, hf⟩ := R.exists_hom (fun χ => T.ev (χ₀ * χ)) (fun t => ((T.hol t).approx.affine aff χ₀ (.id _) (Set.forall_mem_range.2 mem)).unif)
    fun ε h => (tendsto_norm_zero.eventually_le_const h).mono fun _ k _ _ => (T.le_norm _ _).trans k
  replace hf (n : ℕ) t : R.ev (S.eps ^ p ^ n) (f t) = T.ev (S.seq χ₀ n) t := hf t _ ⟨n, rfl⟩
  have lin : IsLin p f := fun a => R.ext (Set.forall_mem_range.2 fun n => by rw [hf, T.lin, R.lin])
  refine far_of F cl sp (fun a => ?_) mem u ⟨lin.isHom cont, fun x => R.ext (Set.forall_mem_range.2 fun n => by rw [hf, (sp n).eq, (u _ (mem n)).eq])⟩
    lin hf (fun m _ => ((near _ fun x _ => hδ' _ x).avoids m).2) B lev.1 ne fun σ m =>
    img_pos _ S.odd c (up _ _) (cut s even _ fun w => Matrix.ext fun _ _ => hδ' _ (recip w)) ((span s).le (Submodule.subset_span ⟨σ, m, rfl⟩))
  obtain ⟨M, h⟩ := BddOver.clm_bound p ⟨_, S.continuous_linear (IsJet.r (C := C)).toLinearMap⟩ ‖a‖
  exact (Asymptotics.isBigO_one_iff C).2 (isBoundedUnder_of ⟨M, fun n => h _ (R.le_norm _ _)⟩)

theorem far {i j} (h : S.Special i χ₀) (up : j ∈ S.up) (ne : j ≠ i) : ∃ (s : Bool) (z : Roots p C), ∀ ξ, IsOfFinOrder ξ → ∃ᶠ N in atTop,
    ∀ k : ℕ → S.H S.v → C, (∀ g, Crys.Bd (k · g)) → (∀ᶠ n in atTop, k n ∈ bar C (F.blocks.half s (S.v, j) (S.seq (S.E.θ z N * (χ₀ * ξ)) n))) →
      S.Spanned (F.blocks.hi (S.v, j)) (S.E.θ z N * (χ₀ * ξ)) k := by
  have := S.charZero
  obtain ⟨s, le, -⟩ := S.opposite i h.up j up ne
  have z : Roots p C := Classical.ofNonempty
  refine ⟨s, z, fun ξ fin => (far_gen F (S.v, j) z (χ₀ * ξ)).mono fun N k => ?_⟩
  have θ := S.E.isOfFinOrder_θ z N
  have cl := S.clean_mul _ (S.clean_mul _ h.clean _ fin) _ θ
  rw [mul_comm] at cl
  have w σ : S.w S.v σ (S.E.θ z N * (χ₀ * ξ)) = (1 - S.wt (S.v, i) (side σ) : ℤ) := by
    rw [Site.w_mul, Site.w_mul, Site.w_of_finOrder _ _ θ, Site.w_of_finOrder _ _ fin, h.w_eq, zero_add, add_zero]
  refine k _ rfl cl (Site.Loc.basis cl (not_forall.1 fun e => ?_)).some s (Finset.prod_ne_zero_iff.2 fun σ _ => Finset.prod_ne_zero_iff.2 fun n m => ?_)
  · obtain ⟨σ, m⟩ := Finset.card_pos.1 ((two_pos.trans_le (S.two_le S.v)).trans_eq (card_cmType S.v s).symm)
    have := Int.cast_injective ((Site.w_of_eq e σ).symm.trans (w σ))
    simp only [(Finset.mem_filter.1 m).2] at this; omega
  · obtain rfl : side σ = s := by_contra fun e => by simp only [if_neg e] at m; simp at m
    rw [w]; norm_cast; dsimp only at *; omega

end ArtinSoluble.L.Crys.CrystallineBlocks
