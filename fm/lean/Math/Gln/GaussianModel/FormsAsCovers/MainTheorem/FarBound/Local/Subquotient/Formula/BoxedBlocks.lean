import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.Excess
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.BlockSum

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃.Script
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit FormsAsCovers.Summit.Diagonal FormsAsCovers.Summit.Diagonal.Pairing FormsAsCovers.Summit.Far.Line Filter Topology
open GaussianFoundations.TestsBoundedBy (even odd)
open Words (length Case)

variable {P P' P₀ K Ψ α ι Arr N : Type} [Divisors P] [Divisors P'] {d d' n r : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ]
  [Fintype α] [DecidableEq α] [Fintype ι] {list : Option α → Terms X X'} {H : (Summit.convex P).Convex} {g : Deg H} {U : P' → ℝ} {t : ℝ} {S : Pairing X'} {f : Lined ι X X'}
  {Λ₀ Λ : Degrees K Ψ} {δ : f.link.Lowering S Λ₀} (s : Script list δ n (t • g) U) {fl : Flow X Λ t} {κ : X.k →ₒ K}

instance : Inhabited (Block α) := ⟨.main⟩

theorem definesAt {θ ε c count b part 𝒰} {I : Type} {𝓘 : Ultrafilter I} {Y : I → Case K Ψ Arr N (WildSymbols X X' α) (OwnSymbol X) (Shared X) (even '' s.Q)} (tied : s.IsTied κ θ)
    (limit : Case.IsLimit c count b part (.map Y 𝓘) 𝒰) (ring : ∀ i, (Y i).F.ring = s.b.frame.ring.map fl.back.toRingHom) (letter : ∀ i e, (Y i).F.letter e = fl.back (s.letter e))
    (const : ∀ i x, Lies s.Q x → (Y i).w (.inr x) = (Y i).P.φ (fl.back (ev (emb K Ψ (κ x))))) {μ} (μ0 : 0 < μ) (large : ∀ᶠ i in 𝓘, μ ≤ (Y i).len)
    (generic : ∀ x ∈ s.b.frame.ring, ∀ η > 0, ∀ᶠ i in 𝓘, IsGeneric (Y i).P.φ (wordOf (Y i)) (Y i).len η (fl.back x))
    (idem : ∀ i p, letI e : FreeRing (Words.Slot _ _ _) := .of (.inr (p, .inl none)); ((Y i).lift part).type (.image (e * e - e)) = 0) (pos : 0 ≤ ε) (small : ∀ i, (Y i).R.C * θ ≤ ε * c)
    (e) (used : .inr (.inr e) ∈ usedBy list) : Orders.DefinesAt (Case.views 𝒰 1) (Case.views 𝒰 0) (.range .inl) (.of (.inr e)) ε := by
  obtain ⟨m, rfl, one, holds⟩ := tied used (l := 𝓘) (W := (Y · |>.unlifted)) (m := (Y · |>.len)) (ρ := fun i x => (wordOf (Y i)).act ((Y i).P.φ (fl.back x)))
    ⟨fun i => have mem (x : s.flat) : (Y i).P.φ (fl.back x) ∈ (wordOf (Y i)).ring := let h := sends_word (Y i) ((ring i).ge ⟨x, s.flat_le x.2, rfl⟩); ⟨h.1, h.2⟩
      ⟨.mk' ⟨⟨fun x => (wordOf (Y i)).act ((Y i).P.φ (fl.back x)), by simp only [OneMemClass.coe_one, map_one]; exact Words.Pair.act_one⟩,
        fun x y => .trans (by simp only [Subring.coe_mul, map_mul]) (Words.Pair.act_mul (mem x) (mem y))⟩
        fun x y => .trans (congrArg (wordOf (Y i)).act (by simp only [Subring.coe_add, map_add])) (Words.Pair.act_add (mem x) (mem y)), fun _ => rfl⟩,
    fun {x} m => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η p => by
      filter_upwards [large, generic x (s.flat_le m) _ (mul_pos p μ0)] with i l h
      have z := μ0.trans_le l
      rw [Line.IsGeneric, OpHom.rank_map, (congrArg RamanujanBound.rank (congrFun (spaces_ops (wordOf (Y i)) (Y i).P.φ) _)).trans (Lift.Worlds.rank_spaceMap _)] at h
      rw [Metric.mem_closedBall, Real.dist_eq, div_sub' z.ne', abs_div, abs_of_pos z, div_le_iff₀ z, mul_comm (Y i).len]
      exact h.trans (mul_le_mul_of_nonneg_left l p.le), large.mono fun _ => μ0.trans_le⟩
    (fun i e => congrArg (fun x => (wordOf (Y i)).act ((Y i).P.φ x)) (letter i e)) fun i x l => congrArg (wordOf (Y i)).act (const i x l)
  refine limit.definesAt pos (one ▸ idem) ((holds.and large).mono fun i h => ⟨_, h.1, ?_⟩)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (small i) (μ0.le.trans h.2)

variable {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} {𝓢 : S.Scene c} [Algebra ℚ 𝓢.R] [RamanujanBound.BigLength 𝓢.R] {φ : Ψ →+* Module.End 𝓢.R 𝓢.N} {V : Boxes.Surface K Ψ P₀}
  {D₀ : V.Offset} {z : P₀ → ℝ} {C : Boxes.Cross V z} (B : Boxes.Blocks (V := valuesOf 𝓢) (Block α) r D₀ C φ) (acts : ∀ x, φ (fl.back x) = Module.toModuleEnd 𝓢.R (S := S.Φ) 𝓢.N (δ.j x))

variable (φ) in
abbrev regroup := φ.comp (moveHom (s.b.g⁻¹ : Site ≃ Site).toEmbedding)

include acts in
theorem regroup_back (x) : s.regroup φ (fl.back x) = s.b.base 𝓢 x := by
  rw [RingHom.comp_apply, moveHom_apply, ← Words.smul_eq_move, ← map_smul]; exact acts _

def Passes : Prop := ∀ k ≠ .top, ∀ x ∈ secs X' (s.a • U), ∀ Z ∈ ({B.Z, B.Z'} : Set _), Z k ⊔ B.rel k ≤ (Z .top ⊔ B.rel .top).comap (s.b.wild 𝓢 x)

variable [Nonempty P] [NeZero d'] {B} (passes : s.Passes B)

include acts passes in
theorem wild_keeps (e) : s.wild 𝓢 κ e ∈ B.lat.base.ring := by
  have key {Z : Block α → Submodule 𝓢.R 𝓢.N} {W : Submodule 𝓢.R (Block α → 𝓢.N)} {k : Block α} {u} (e : W = .pi .univ Z) (l : Z k ≤ (Z .top).comap u) : ∀ v ∈ W, k.send (𝒱 := valuesOf 𝓢) u v ∈ W :=
    e ▸ fun _ m => Submodule.le_comap_single_pi Z (l (m k trivial))
  obtain ⟨k, x⟩ | x := e <;> simp only [wild] <;> split_ifs with m
  · exact ⟨key B.hi_lat (passes k m.1 _ m.2.1 _ (.inl rfl)), key B.lo_lat (passes k m.1 _ m.2.1 _ (.inr rfl))⟩
  · exact B.lat.base.ring.zero_mem
  · rw [← s.regroup_back acts, show ev (emb K Ψ (κ x)) = _ from (map_move even _ (map_smul (emb K Ψ)) _).symm, fl.const]
    exact mem_base (B.lat.move (s.b.g⁻¹ : Site ≃ Site).toEmbedding) (C.degrees.const 0 (move even (κ x)))
  exact B.lat.base.ring.zero_mem

variable (κ) in
abbrev case (F : Words.Letters Arr (OwnSymbol X) (Shared X) C.degrees (even '' s.Q)) (R : Words.Rule Arr N) : Case K Ψ Arr N (WildSymbols X X' α) (OwnSymbol X) (Shared X) (even '' s.Q) :=
  ⟨_, F, R, B.lat.move (s.b.g⁻¹ : Site ≃ Site).toEmbedding, s.wild 𝓢 κ, s.wild_keeps acts passes, s.commute_wild (s.regroup_back acts)⟩

variable [DecidableEq ι] {H' : (Summit.convex P').Convex} {fits : f.lines.Fits H H'} {h : Deg H'} {M : Sheet 𝓢.T.A X H (valuesOf 𝓢)} {𝓐 : Set S.E} {θ : X.self.Cˣ}
  (blur : IsBlur f.link 𝓢 M ((moveHom even).comp fl.φ.toRingHom) s.b.J 𝓐) (undo : ∀ x ∈ 𝓐, SemiconjBy (cst S f.link θ) (moveHom s.b.J x) x) (same : 𝓢.G = length (valuesOf 𝓢))
  {𝒰 : Set (Lift.Chart (X'.self.all.rich H'))} {ξ : Lift.Frac (X'.self.all.rich H') → Submonoid.center Ψ}

variable (B fl M fits h ξ) in
structure Divides (Y Y' : Submodule 𝓢.R 𝓢.N) (q : Lift.Frac (X'.self.all.rich H')) : Prop where
  base : ∀ x ∈ ({q.1.u, q.1.s q.2} : Set _), letI a := f.link.fn (ev (fl.φ (f.low H' (RamanujanBound.Axes.Form.x x)))); (∀ y, Commute (f.low H' x.x) y) ∧ S.x a = S.y a
  remove : letI w x := s.b.wild 𝓢 (f.link.fn (ev (fl.φ (f.low H' x)))); IsUnit (w q.1.u.x) ∧ w q.1.u.x * φ (ξ q) = w (q.1.s q.2).x ∧ ∃ Z ≤ Y',
    Y.map (w (q.1.s q.2).x) ≤ Y.map (w q.1.u.x) ⊔ Z ∧ Z.comap (w q.1.u.x) ≤ B.Z' .main ⊔ B.rel .main
  dead : ∃ Z, s.plain 𝓢 Y' ≤ s.plain 𝓢 Z ∧ S.IsFull Z ∧ 𝓢.G (s.plain 𝓢 Z) ⊥ ≠ ⊤ ∧
    ∀ v : Fin (4 * n + 1), v.1 = d' + 1 + n → closedRow 𝓢 ((twists n s.D (t • g) (0, v) + 0) ∘ f.fst) Z ≤ (M.row (fits.mid ((d' + 1) • h + q.1.u.g))).lo

theorem _root_.FormsAsCovers.Summit.Far.Subquotient₃.word_map {R A : Type} [Ring R] [AddCommGroup A] [Module R A] (G : Gauge R) {ψ : Ψ →+* Module.End R A} (L : Subring Ψ) {u : Module.End R A}
    (comm : ∀ x, Commute (ψ x) u) {Y Z} (l : Y ≤ Submodule.comap u Z) : word G ψ L Y ≤ (word G ψ L Z).comap u :=
  closure_keeps G (times_le.2 fun x m v i => Set.mem_of_eq_of_mem (s := (times ψ L Z : Set A)) (LinearMap.congr_fun (comm x) v).symm (mem_times m (l i)))

variable {k : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d} {k' : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ C.degrees.sec d}
  (ρ : Ray n (centred n g) (fits.mid h) (s.frame k fl k')) (real : s.IsTrue κ) (T : ℕ+) (far : d' + 1 ≤ n ∧ (Lift.numbers d').b ≤ n) (mem : ∀ q, ∃ c, (ξ q).1 ∈ C.degrees.sec c)
  (R : Words.Rule (Lift.Sym (X'.self.all.rich H')) N)

theorem isWord : letI Y := s.case κ acts passes (s.letters ρ real T far mem) R; IsWord (s.frame k fl k') (Y.P.φ.comp (moveHom Y.F.J)) (wordOf Y) :=
  isWord_pair _ _ _ fun _ => (s.letters ρ real T far mem).move_mem

include acts same in
theorem plain_eq (Y) : s.plain 𝓢 Y = word (length (valuesOf 𝓢)) (s.regroup φ) (s.b.frame.ring.map fl.back.toRingHom) Y := by
  rw [plain, same, show s.b.base 𝓢 = (s.regroup φ).comp fl.back.toRingHom from (RingHom.ext (s.regroup_back acts)).symm]
  exact congrArg (length (valuesOf 𝓢)).closure (iSup_image (f := fl.back) (t := s.b.frame.ring) (g := fun x => Y.map (s.regroup φ x))).symm

include same in
theorem span_eq (Y : Block α → Submodule 𝓢.R 𝓢.N) :
    (s.case κ acts passes (s.letters ρ real T far mem) R).P.span (s.frame k fl k').ring (.pi .univ Y) = .pi .univ (s.plain 𝓢 <| Y ·) := by
  exact (word_pi (𝒱 := valuesOf 𝓢) (φ := s.regroup φ) (fun _ => rfl) Y).trans (congrArg _ (funext fun j => (s.plain_eq acts same _).symm))

set_option maxHeartbeats 1600000 in
include same in
theorem codes {L e η G'} {Y : Block α → Submodule 𝓢.R 𝓢.N} (contracts : Contracts 𝓢) (le : L ≤ n) (row : (ρ.row (d' + 1 : ℕ)).1 = d' + 1 + n) (fin : 𝓢.G (s.plain 𝓢 (Y .main)) ⊥ ≠ ⊤)
    (spells : Spells (s.onRows 𝓢 0 none) (s.onRows 𝓢 1 <| some ·) ρ ((s.regroup φ).comp (moveHom (evenMap even))) L e (blur.corner undo s.b.off s.b.n) (s.plain 𝓢 <| Y ·) G'
      fun j => coords 𝓢 s.b (0, ρ.row j)) (divides : ∀ q, q.1 ∈ 𝒰 → ∃ Y', s.Divides fl B fits h M ξ (Y .main) Y' q) :
    letI Z := s.case κ acts passes (s.letters ρ real T far mem) R; letI im b := (wordOf Z).hi.map (FreeRing.lift (symbols Z) (polyOf list b))
    Localises (𝒱 := valuesOf 𝓢) (wordOf Z) (s.plain 𝓢 <| Y ·) G' η →
      Nonempty (Codes ρ (Z.P.φ.comp (moveHom Z.F.J)) (wordOf Z) 𝒰 ξ L (e + 2 * η) (im false) (im true ⊔ im false) (blur.corner undo s.b.off s.b.n)) := fun near => by
  let Z := s.case κ acts passes (s.letters ρ real T far mem) R
  have value b : FreeRing.lift (symbols Z) (polyOf list b) = _ := .trans (congrArg (fun a => FreeRing.lift (Sum.elim (s.wild 𝓢 κ) a) _)
    (funext fun e => congrArg (LinearMap.compLeft · (Block α)) (s.regroup_back acts (s.letter e)))) (s.lift_poly 𝓢 contracts κ b)
  have fixed {F : Type} [OpField F] {x : F} (c : ∀ y, Commute x y) : Lies ∅ x := .of_fixed (FormsAsCovers.Near.Lift.fixed_of_central (Subring.mem_center_iff.2 (c · |>.symm)))
  have central q y : Commute (ξ q).1 y := (Submonoid.mem_center_iff.1 (ξ q).2 y).symm
  have still q J : move J (ξ q).1 = ξ q := move_eq_self J (fixed (central q)) nofun
  beta_reduce; erw [value, value]
  refine spells.codes near (fun q m => ?_) (fun _ => rfl) (fun b => value b ▸ (poly_onPairs (e := (Z.single.comap .inl).spaces.e) (onPencil_eq Z (s.countable.image _)) _).1)
    (fun q => ?_) (s.isWord acts passes ρ real T far mem R) le (same ▸ fin)
  swap
  · have base := mem_base Z.P (mem q).choose_spec
    rw [RingHom.comp_apply, moveHom_apply, still]
    exact ⟨word_map _ _ (fun x => (central q x).symm.map Z.P.φ) base.1, word_map _ _ (fun x => (central q x).symm.map Z.P.φ) base.2⟩
  obtain ⟨Y', base, ⟨⟨u, unit⟩, ratio, A, sub, remove, lo⟩, _, inside, full, small, dead⟩ := divides q m
  have first := base _ (.inl rfl); have second := base _ (.inr rfl)
  beta_reduce at unit ratio remove lo
  have comm {x : X.self.Fn} (c : ∀ y, Commute x y) y : Commute (s.b.base 𝓢 y) (s.b.wild 𝓢 (f.link.fn (ev (fl.φ x)))) :=
    s.b.commute_wild 𝓢 ((Nominal.lies y).apart (lies_move even (lies_hom f.link.fn (lies_move even (lies_hom fl.φ (fixed c))))) (by simp))
  obtain ⟨y, back⟩ := fl.onto.2 (ξ q)
  have eq : (s.regroup φ).comp (moveHom (evenMap even)) (ξ q) = φ (ξ q) := by simp only [RingHom.comp_apply, moveHom_apply, still]
  have all v L : Commute (onTwist 𝓢 s.b v L) (φ (ξ q)) := by
    have c x : Commute y x := .of_map fl.back.injective (back ▸ central q _)
    rw [show φ (ξ q) = s.b.base 𝓢 y by rw [← s.regroup_back acts, back, RingHom.comp_apply, moveHom_apply, still]]
    exact .sum_left _ _ _ fun _ _ => .list_sum_left _ _ <| List.forall_mem_map.2 fun p _ =>
      ((c _).symm.map (s.b.base 𝓢)).mul_left (s.b.commute_wild 𝓢 ((fixed c).apart (Nominal.lies _) (by simp))).symm
  have inv y := (unit ▸ comm first.1 y).units_inv_right
  rw [eq]
  refine ⟨fun y => ⟨first.1 y, second.1 y⟩, all .., fun _ => all .., u, s.plain 𝓢 A, fun x => ?_, ?_, fun x m => ?_,
    fun x m i _ => dead _ row (shut_le_comap_act_cst 𝓢 _ _ _ ((Submodule.mem_iInf _).1 (s.b.word_le_iInf_comap_shut 𝓢 full small (inside (word_mono le_rfl sub m))) (_, i)))⟩
  · rw [← Module.End.mul_apply u.1, unit, ratio]; exact ⟨coords_wild s.b blur undo first.2 .., coords_wild s.b blur undo second.2 ..⟩
  · rw [show u.1 * _ = _ from unit ▸ ratio, Gauge.map_left, ← same]
    refine (𝓢.G.closure_left ..).trans (𝓢.G.eq_zero (times_le.2 fun x m v i => ?_))
    obtain ⟨_, ⟨a, i, rfl⟩, b, j, sum⟩ := Submodule.mem_sup.1 (remove ⟨v, i, rfl⟩)
    refine Submodule.mem_sup.2 ⟨_, ⟨_, mem_word m (le_word i), rfl⟩, _, mem_word m (le_word j), .trans ?_ (LinearMap.congr_fun (comm second.1 x) v)⟩
    rw [Module.End.mul_apply, ← sum, map_add, unit]; exact congrArg (· + _) (LinearMap.congr_fun (comm first.1 x) a).symm
  refine ((congrArg _ B.lo_lat).trans (s.span_eq acts passes same ρ real T far mem R _)).ge (Submodule.le_comap_single_pi (fun j => s.plain 𝓢 (B.Z' j ⊔ B.rel j)) ?_)
  simpa only [Submodule.mem_comap, ← Module.End.mul_apply, u.inv_mul, Module.End.one_apply] using word_map 𝓢.G s.b.frame.ring inv (Z := B.Z' .main ⊔ B.rel .main)
    (fun v i => lo (by rwa [Submodule.mem_comap, ← unit, ← Module.End.mul_apply, u.mul_inv])) m

end FormsAsCovers.Summit.Far.Subquotient₃.Script
