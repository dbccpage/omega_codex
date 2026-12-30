import Gln.GaussianModel.Ramanujan.Descent.Main
import Gln.GaussianModel.ArthurParameters.Tower.ExternalProduct

namespace ArthurParameters.Tower

open CategoryTheory Limits Real Set RamanujanBound Slicing Axes Axes.Large Lines Descent
open scoped ENNReal

set_option linter.unusedSectionVars false

section

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [NeZero r] {s : Scale r} {X Y : 𝔸.Large R} {A : 𝔸.Mod R} {x : Subring.center B}
  {n : ℕ} {σ : Stability (𝔸.Mod R)}

theorem tame_of (b₀ : 0 ≤ s.b₀) (neg : ∀ a, ∀ j < 0, X.hl a j = 0) (fin : ∀ b : ℕ, X.hl (b • 𝔸.h) 0 ≠ ∞) : Tame s X :=
  ⟨Finset.sum_eq_zero fun _ _ => ENNReal.tsum_eq_zero.2 fun j => neg _ _ j.2, ENNReal.sum_ne_top.2 fun d m => by
    lift d to ℕ using b₀.trans (Finset.mem_Icc.1 m).1
    rw [tsum_singleton, natCast_zsmul]; exact fin _⟩

theorem hrank_cone_eq_zero (l : A.obj ⟶ X) (low : (s.lines R).below 1 ((FinPart.map (𝔸.U R)).obj A))
    (up : (s.lines R).Upper (1 / 4) ((𝔸.U R).obj (cone l))) (hx : x.1 ∈ 𝒜 (n • 𝔸.h)) (small : r * n ≤ s.v) (b₀ : 0 ≤ s.b₀)
    (range : ∀ a (j : ℤ), j < 0 ∨ r < j → X.hl a j = 0) (fin : ∀ b : ℕ, X.hl (b • 𝔸.h) 0 ≠ ∞)
    (ghost : ∀ b : ℕ, ∀ j > 0, hrank (times x (n • 𝔸.h) X) (b • 𝔸.h) j = 0) :
    (𝔸.U R).map (times (x ^ r) (r • n • 𝔸.h) (cone l)) = 0 := by
  have := s.pos; have := s.le
  have step (i : ℕ) (h : i ≤ r) : VanishesIntoDegreesAbove s.b₀ (r - i) ((𝔸.U R).map (times (x ^ i) (i • n • 𝔸.h) X)) := by
    induction i with
    | zero =>
      exact .of_source (fun a m j h => cohomologyLength_underlying_eq_zero s (J := Ioi (r : ℤ))
        (Finset.sum_eq_zero fun _ _ => ENNReal.tsum_eq_zero.2 fun j => range _ _ (.inr j.2)) (.inl rfl) m (by simpa using h)) _
    | succ i ih =>
      rw [pow_succ, times_mul (x := x ^ i) (SetLike.pow_mem_graded i hx) x (succ_nsmul' _ i).symm, Functor.map_comp, Nat.cast_succ, ← sub_sub]
      refine (ih (by omega)).comp fun a m => nonpos_iff_eq_zero.1 ((hrank_U_le s _ (.inl rfl) m _).trans_eq
        (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b m => ?_)))
      lift b to ℕ using b₀.trans (Finset.mem_Icc.1 m).1
      rw [hrank_comp_iso, hrank_twist, natCast_zsmul, smul_smul, ← add_smul]; exact ghost _ _ (by omega)
  have high : (s.lines R).Upper (1 / 4 - s.ε) ((𝔸.U R).obj ((𝔸.twist R (r • n • 𝔸.h)).obj (cone l))) := by
    rw [smul_smul, ← natCast_zsmul]
    exact (upper_twist (s.turns_lines R (n := -(r * n : ℕ)) (by rw [abs_neg]; exact_mod_cast small)).below (by rw [neg_smul, neg_add_cancel]) up).of_iso
      ((𝔸.twistU R (r * n : ℕ)).app _).symm
  have tame : Tame s ((𝔸.twist R (r • n • 𝔸.h)).obj X) := tame_of b₀ (by simp +contextual [range]) fun _ => by
    rw [cohomologyLength_twist₂, smul_smul, ← add_smul]; exact fin _
  obtain ⟨M, V, u, q, t, le, ge⟩ := exists_trunc s.b₀ 0 ((𝔸.U R).obj ((𝔸.twist R (r • n • 𝔸.h)).obj X))
  have hl a (m : a ∈ Lines.box r s.b₀) j : M.hl a j = ({0} : Set ℤ).indicator (((𝔸.U R).obj ((𝔸.twist R (r • n • 𝔸.h)).obj X)).hl a) j := by
    rw [cohomologyLength_trunc_left t.isExt le ge m]
    obtain h | rfl | h := lt_trichotomy j 0
    exacts [by simp [h.ne, cohomologyLength_underlying_eq_zero s tame.neg (.inl rfl) m h], by simp, by simp [h.ne', h.not_ge]]
  have finite : isFin _ M := (esize_le_hsum s (j := 0) (.inl rfl) (fun a m j h => by simp [hl a m, h.ne]) le hl).trans_lt
    (ENNReal.mul_lt_top (by simp) tame.fin.lt_top)
  obtain ⟨v, e⟩ := t.lift _ (step r le_rfl V q (by simpa using ge))
  refine ((tri_cone l).map (𝔸.U R)).cancel_right
    ((Perp.shift_iff 1).2 (high.shift (θ := 1) (-1) (by push_cast; linarith [pi_gt_three]) _ low)) ?_
  rw [← Functor.map_comp, times_comm, Functor.map_comp, ← e, Category.assoc, high ⟨M, finite⟩ (s.below_of_box le) (u ≫ _), comp_zero, comp_zero]

theorem off_cone (h : Standard s σ) {M N : GrMod 𝒜 (ModuleCat.{0} R)} (u : A.obj ⟶ (𝔸.of R).obj N) (low : σ.below (3 / 4) A)
    (up : (s.lines R).Upper (1 / 4) ((𝔸.U R).obj (cone u))) (hx : x.1 ∈ 𝒜 (n • 𝔸.h)) (small : r * n ≤ s.v) (b₀ : 0 ≤ s.b₀)
    (sat : ∀ b : ℕ, IsIso ((𝔸.toH₀ R (b • 𝔸.h)).app N)) (fin : ∀ a, elen (N.obj a) ≠ ∞) (f : M ⟶ N) [Mono f]
    (epi : ∀ b : ℕ, b ≤ s.b₁ → Epi (f.app (b • 𝔸.h)))
    (poles : ∀ (b : ℕ) (m : N.obj (b • 𝔸.h)), ∃ (k : ℕ) (t : _), f.app _ t = N.act _ (k • n • 𝔸.h + b • 𝔸.h) (x.1 ^ k) m)
    (ghost : ∀ b : ℕ, ∀ j > 0, hrank (times x (n • 𝔸.h) ((𝔸.of R).obj M)) (b • 𝔸.h) j = 0) : Off x (cone u) := by
  have := s.pos; have := s.le; have := pi_gt_three
  have t : IsTri ((𝔸.of R).map f) ((𝔸.of R).map (cokernel.π f)) := 𝔸.isTri_of (.mk (ShortComplex.exact_cokernel f))
  have neg (M : GrMod 𝒜 (ModuleCat.{0} R)) a j (l : j < 0) := cohomologyLength_of_obj_eq_zero (𝔸 := 𝔸) M a (.inl l)
  have inj a : ((𝔸.of R).obj M).hl a 0 ≤ hrank ((𝔸.of R).map f) a 0 := by
    obtain ⟨d, t⟩ := t.inv
    grw [cohomologyLength_eq_hrank_add t, hrank_le_src d, cohomologyLength_shift₂, neg _ _ _ (by simp), zero_add]
  have fN (b : ℕ) : ((𝔸.of R).obj N).hl (b • 𝔸.h) 0 ≠ ∞ := by rw [cohomologyLength_of_zero_eq_elen]; exact fin _
  have fM a := ne_top_of_le_ne_top (fN a) ((inj _).trans (hrank_le_tgt ..))
  obtain ⟨l, e⟩ := exists_lift_of_near h (tame_of b₀ (neg M) fM) (tame_of b₀ (neg N) fN) (f := (𝔸.of R).map f) (fun b m => by
    lift b to ℕ using b₀.trans m.1
    have : Epi (f.app _ ≫ (𝔸.toH₀ R (b • 𝔸.h)).app N) := epi_comp' (epi b m.2) inferInstance
    have := @imageLength_of_epi _ _ _ _ _ _ (@epi_of_epi_fac _ _ _ _ _ _ _ _ this ((𝔸.toH₀ R (b • 𝔸.h)).naturality f).symm)
    rw [natCast_zsmul, ENNReal.ofReal_zero, add_zero, two_mul]
    exact add_le_add (inj _) ((cohomologyLength_Qh_obj ..).trans ((hrank_largeLocalisation_map ..).trans this).symm).le) low u
  have ext := (ext_comp e).iso₃ t.coneIso
  have z := Tower.hrank_cone_eq_zero l (h.turns_U.below low).mono ((ext.map (𝔸.U R)).upper₁ up
    (upper_U s (Finset.sum_eq_zero fun _ _ => ENNReal.tsum_eq_zero.2 fun j => neg _ _ _ j.2))) hx small b₀ (fun a _ => cohomologyLength_of_obj_eq_zero M a) fM ghost
  refine .ext ext (off_of_hrank (SetLike.pow_mem_graded r hx) fun b j => ?_) (off_of fun b m => ?_)
  · have := (hrank_le_hrank_up ((𝔸.toSpace.push R).map (times (x ^ r) (r • n • 𝔸.h) (cone l))) b j).trans_eq
      ((congrArg (hrank · _ j) z).trans (hrank_zero ..))
    simpa using this
  · obtain ⟨m, rfl⟩ := (ModuleCat.epi_iff_surjective ((cokernel.π f).app _)).1 inferInstance m
    obtain ⟨k, t, e⟩ := poles b m
    refine ⟨k, ?_⟩
    rw [← Pairing.Tot.map_of, ← Pairing.Tot.map_smul, Pairing.Tot.smul_of N (SetLike.pow_mem_graded k hx) rfl, ← e, Pairing.Tot.map_of, Pairing.Tot.of_eq_zero]
    exact congr(($(cokernel.condition f)).app _ t)

end

open Variety GrMod Descent.Cube

variable {k : Type} [Field k] {X : Variety k}

section

variable {C : Type*} [Category C] [Preadditive C] {R : Type} [Ring R] (N : X.Sheaf C) (U : C ⥤ ModuleCat.{0} R) [U.Additive]

def HasPoles (r : ℕ) (h : X.G) (y : X.A) (b₁ : ℕ) : Prop := ∃ (P : Submodule X.A (N.mod U)) (_ : (N.mod U).Homog P) (σ : X.Form) (y' : X.A),
  y = y' * σ.val ∧ (∀ r, ∀ m ∈ P, N.op U r m ∈ P) ∧
  (∀ b : ℕ, ∀ x ∈ (N.mod U).deg (b • h), (b ≤ b₁ → σ.val • x ∈ P) ∧ ∃ l : ℕ, y ^ l • x ∈ P) ∧
  ∀ i < r, ∀ b : ℕ, ∀ x ∈ (((N.mod U).sub P).H (i + 1)).deg (b • h + σ.deg), y' • x = 0

variable {N U}

theorem HasPoles.exists_sub {r h y b₁} (p : HasPoles N U r h y b₁) {g} (hy : y ∈ X.deg g) :
    ∃ (M : X.Sheaf (ModuleCat.{0} R)) (f : M ⟶ N.map U), (∀ a, Function.Injective (f.app a)) ∧ (∀ b ≤ b₁, Function.Surjective (f.app (b • h))) ∧
      (∀ (b : ℕ) x, ∃ (l : ℕ) (t : _), f.app _ t = U.map (N.act (b • h) (l • g + b • h) (y ^ l)) x) ∧
      ∀ i < r, ∀ b : ℕ, ∀ x ∈ ((M.mod (𝟭 _)).H (i + 1)).deg (b • h), y • x = 0 := by
  obtain ⟨P, _, σ, y', eq, op, poles, higher⟩ := p
  obtain ⟨M, f, inj, range⟩ := exists_subsheaf (P.comap (LinearMap.lsmul _ _ σ.val)) fun r x e => by simpa using op r _ e
  refine ⟨M, f, inj, fun b le x => (range _ _).2 ((poles b _ (N.of_mem U x)).1 le), fun b x => (poles b _ (N.of_mem U x)).2.imp fun l m => (range _ _).2 ?_, fun i lt b x d => ?_⟩
  · rw [← N.smul_of U (SetLike.pow_mem_graded l hy) rfl]; exact P.smul_mem _ m
  obtain ⟨ι, of⟩ : ∃ ι : M.mod (𝟭 _) ⟶ N.mod U, ∀ a y, ι.hom (M.of (𝟭 _) a y) = N.of U a (f.app a y) :=
    ⟨M.descHom (𝟭 _) _ (fun a => (N.of U a).comp (f.app a).hom.toAddMonoidHom)
      (fun a b x hx y => (congrArg (N.of U b) congr($(f.comm a b x) y)).trans (N.of_act U hx _)) fun _ _ => N.of_mem U _, fun _ _ => descHom_of ..⟩
  have part a y : N.part U a (ι.hom y) = f.app a (M.part (𝟭 _) a y) := by
    induction y using mod_induction with
    | add _ _ a b => simp only [map_add, a, b]
    | of b y => obtain rfl | n := eq_or_ne b a; exacts [by rw [of, N.part_of, M.part_of], by simp [of, part_of_ne _ _ n]]
  have hι : Function.Injective ι.hom := fun y z e => M.part_ext _ fun a => inj a (by rw [← part, ← part, e])
  have mem y : (σ.val • ι.hom) y ∈ P := by
    induction y using mod_induction with
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | of a y => rw [LinearMap.smul_apply, of]; exact (range a _).1 ⟨y, rfl⟩
  have le : P ≤ ι.hom.range := (N.mod U).le_of_homog fun a y e b => by
    obtain ⟨y, rfl⟩ := (N.mem_deg U).1 e
    obtain ⟨t, rfl⟩ := (range a y).2 (P.smul_mem _ b)
    exact ⟨_, of a t⟩
  let u := (σ.val • ι.hom).codRestrict P mem
  let v := (LinearEquiv.ofInjective _ hι).symm.toLinearMap ∘ₗ Submodule.inclusion le
  have e : v ∘ₗ u = LinearMap.lsmul _ _ σ.val := LinearMap.ext fun y => hι (by simp [u, v])
  have z := higher i lt b (X.mapH _ u x) (Mod.mapH_mem (N := (N.mod U).sub P) (fun g y e => (N.mod U).smul_mem' σ.mem (ι.map_mem e) (add_comm ..)) d)
  rw [eq, mul_smul, ← mapH_lsmul σ.val x, ← e, ← mapH_mapH, ← map_smul]
  exact (congrArg _ z).trans (map_zero _)

end

variable [X.Projective] (c : Pairing.Coords X) (𝒜 : X.Alg) {K : Type} [Field K] {C : LenCat K} {n : ℕ}

abbrev toAlg : Axes.Hom (c.S.axes c.polarises) (c.axes 𝒜) := ⟨.id _, algebraMap _ _, fun _ _ => 𝒜.algebraMap_mem, rfl, fun _ => rfl⟩

variable {𝒜}

noncomputable abbrev elements {C : Type*} [Category C] [Preadditive C] {R : Type} [Ring R] (N : GrMod 𝒜.deg C) (U : C ⥤ ModuleCat.{0} R) [U.Additive] :
    (c.affine 𝒜).Elements id (N.map U) ((plain N).mod U) :=
  ⟨fun _ _ => rfl, (plain N).of U, (plain N).of_injective U, (plain N).mem_deg U, (plain N).of_act U⟩

def HasSections (e : Enlargement C) (N : GrMod 𝒜.deg C) : Prop :=
  ∀ b : ℕ, BijOn (X.toH ((plain N).mod e.F)) (((plain N).mod e.F).deg (b • c.S.deg)) ((((plain N).mod e.F).H 0).deg (b • c.S.deg))

theorem off_cutoff {s : Scale c.r} {e : Enlargement C} {σ : Stability ((c.axes 𝒜).Mod e.R)} {σ' : Stability ((c.S.axes c.polarises).Mod e.R)} (h : Standard s σ)
    (h' : Standard s σ') {N : GrMod 𝒜.deg C} (a : Cutoff s σ (((c.axes 𝒜).of e.R).obj (N.map e.F))) (sat : HasSections c e N) {y : X.A}
    (hy : y ∈ X.deg (n • c.S.deg)) (p : HasPoles (plain N) e.F c.r c.S.deg y s.b₁.toNat) (b₀ : 0 ≤ s.b₀) (small : c.r * n ≤ s.v) {x : Subring.center 𝒜.B}
    (hx : algebraMap _ _ y = x.1) : Off x (cone a.j) := by
  have := s.pos; have := s.le
  let 𝔸' := c.S.axes c.polarises
  let φ := toAlg c 𝒜
  obtain ⟨M, f, inj, epi, poles, higher⟩ := p.exists_sub hy
  have : Mono f := (GrMod.mono_iff f).2 fun a => (ModuleCat.mono_iff_injective _).2 (inj a)
  let y' : Subring.center X.A := ⟨y, by simp [Subring.center_eq_top]⟩
  have i : (φ.push e.R).obj (((c.axes 𝒜).of e.R).obj (N.map e.F)) ≅ (𝔸'.of e.R).obj ((plain N).map e.F) :=
    (φ.pushOf e.R).app _ ≪≫ (𝔸'.of e.R).mapIso (Hom.isoMk' (fun _ => .refl _) fun _ _ _ m =>
      (Category.comp_id _).trans (((N.map e.F).restrict_act _ _ φ.mem m).trans (Category.id_comp _).symm))
  let u := (φ.push e.R).map a.j ≫ i.hom
  have iso : cone u ≅ (φ.push e.R).obj (cone a.j) := coneCongr (.refl _) i (Category.id_comp _).symm ≪≫ coneMap ..
  refine .of_push φ (y := y') hy hx (Tower.off_cone h' (x := y') (A := (FinPart.map (φ.push e.R)).obj a.A) u
    (((h.turns_push φ h').below a.below).mono (by linarith [a.mem.2]))
    ((a.lines.mono (by linarith [a.mem.1])).of_iso ((𝔸'.U e.R).mapIso iso ≪≫ (φ.pushCompUnderlyingIso e.R).app _).symm) hy small b₀
    (fun b => (((c.S.fits c.polarises).elements (plain N) e.F).isIso_iff _).2 (sat b)) (fun _ => (e.elen_obj _).trans_ne ENNReal.ofReal_ne_top) f
    (fun b l => (ModuleCat.epi_iff_surjective _).2 (epi b (by omega))) poles (fun b i l => ?_) |>.of_iso iso)
  lift i to ℕ using l.le
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < i by omega)
  obtain lt | le := lt_or_ge i c.r
  · exact hrank_times_eq_zero (c.S.fits c.polarises) hy (higher i lt b)
  · exact nonpos_iff_eq_zero.1 ((hrank_le_src ..).trans_eq (cohomologyLength_of_obj_eq_zero M _ (.inr (by omega))))

structure Roofs (e : Enlargement C) (L : Fin n → (c.axes 𝒜).Line) (b : ℕ) (M : ℝ) (η : ℕ → ℝ) (ρ : ℕ → ℕ) (T : Fin n → Bool → Finset K)
    (N : Descent.Cube n ⥤ GrMod 𝒜.deg C) : Prop where
  saturated (v) : HasSections c e (N.obj v)
  size : ∀ d ≤ b, len ((N.obj corner).obj (d • c.S.deg)) ≤ M
  disjoint (i) : Disjoint (T i true) (T i false)
  card (j : Fin n) (i : ℕ) : j < i → (T j true).card + (T j false).card ≤ ρ i
  ratio (v i σ) : v.side i = some σ → ∀ a, Ratio (∏ t ∈ T i σ, (.X - .C t)) ((N.obj v).act a (a + (L i).deg) (L i).x) ((N.obj v).act a _ (L i).y)
  near (i : Fin n) (u v) (f : u ⟶ v) : Step i u v → ∀ d ≤ b, isoError ((N.map f).app (d • c.S.deg)) ≤ η (ρ i)

set_option maxHeartbeats 800000 in
theorem exists_descent (p : ℕ) [Fact p.Prime] [CharP k p] (reg : (c.axes 𝒜).Regular) (L : Fin n → (c.axes 𝒜).Line) {ε : ℝ}
    (scale : ∀ m > 0, ∀ d v : ℕ, ∃ (s : Scale c.r) (j : ℕ), s.b₀ = 0 ∧ v ≤ s.v ∧ 0 < j ∧ ε * s.b₁ + d ≤ j * (m : ℕ) ∧ c.r * ((d + j) * m) ≤ s.v) {m : ℕ}
    (hm : 0 < m) (d : ℕ) : ∃ b j : ℕ, ε * b + d ≤ j * m ∧ ∀ M, ∀ δ > 0, ∃ η W : ℕ → ℝ, (∀ l, 0 < η l) ∧
      ∀ {K : Type} [Field K] [Algebra k K] {C : LenCat K} (e : Enlargement C) (N : Descent.Cube n ⥤ GrMod 𝒜.deg C) (ρ T), Roofs c e L b M η ρ T N →
        ∃ (A : (c.axes 𝒜).Mod e.R) (Q : _), IsExt A.obj (((c.axes 𝒜).of e.R).obj ((N.obj corner).map e.F)) Q ∧
          Descends (fun i => (L i).deg) δ (W (ρ n)) A ∧
          (∀ y ∈ X.deg (((d + j) * m) • c.S.deg), HasPoles (plain (N.obj corner)) e.F c.r c.S.deg y b → ∀ x : Subring.center _, algebraMap _ _ y = x.1 → Off x Q) ∧
          ∀ g ∈ AddSubmonoid.closure (.range fun i => (L i).deg), ∀ f : Subring.center _, Inverts g f.1 (N.obj corner) → IsIso (times f g Q) := by
  obtain ⟨v₁, std⟩ := exists_standard reg
  obtain ⟨v₂, std'⟩ := exists_standard (Axes.Over.regular (𝔸 := c.S.axes c.polarises) (S := c.S) (M := X.O) ⟨.refl _, fun _ _ => .rfl, fun _ _ => rfl⟩ c.polarises
    ((c.polarises.eventually_good X.O 0).mono fun n h => zero_add (n • c.S.deg) ▸ h.higher))
  obtain ⟨v₃, gentle⟩ := exists_gentle L
  obtain ⟨s, j, b₀, big, hj, b₁, small⟩ := scale m hm d (v₁ + v₂ + v₃)
  obtain ⟨w, hw, gentle⟩ := gentle s (by omega)
  refine ⟨s.b₁.toNat, j, by rwa [← Int.cast_natCast, Int.toNat_of_nonneg (by linarith [s.le_far, s.far_le])], fun M δ hδ => ?_⟩
  obtain ⟨η, W, pos, H⟩ := exists_cutoff s L hw (ENNReal.toReal_nonneg (a := ∑ _ ∈ Finset.Icc s.b₀ s.b₁, .ofReal M)) hδ
  refine ⟨η, W, pos, fun {K} _ _ C e N ρ T N' => ?_⟩
  have z {R : Type} [Ring R] (f : k →+* R) : (p : R) = 0 := by rw [← map_natCast f, CharP.cast_eq_zero, map_zero]
  have zR := z ((algebraMap K e.R).comp (algebraMap k K))
  have : SameChar 𝒜.B e.R := ⟨p, Fact.out, z (algebraMap k _), zR⟩
  have : SameChar X.A e.R := ⟨p, Fact.out, z (algebraMap k X.A), zR⟩
  obtain ⟨σ, h⟩ := std s (by omega) e.R
  obtain ⟨σ', h'⟩ := std' s (by omega) e.R
  have sat v (d : ℤ) (l : 0 ≤ d) : IsIso (((c.axes 𝒜).toH₀ e.R (d • (c.axes 𝒜).h)).app ((N.obj v).map e.F)) := by
    lift d to ℕ using l
    rw [natCast_zsmul]
    exact ((elements c (N.obj v) e.F).isIso_iff _).2 (N'.saturated v d)
  have hl v (d : ℤ) (l : 0 ≤ d) := have := sat v d l; (cohomologyLength_of_zero_eq_elen (𝔸 := (c.axes 𝒜)) ((N.obj v).map e.F) (d • (c.axes 𝒜).h)).trans (e.elen_obj _)
  have sum v : (((c.axes 𝒜).of e.R).obj ((N.obj v).map e.F)).hsum s {0} = ∑ d ∈ .Icc s.b₀ s.b₁, .ofReal (len ((N.obj v).obj (d • (c.axes 𝒜).h))) :=
    Finset.sum_congr rfl fun d l => (tsum_singleton ..).trans (hl v d (b₀ ▸ (Finset.mem_Icc.1 l).1))
  have root v i b q := rooted_of (L := L i) (N := (N.obj v).map e.F) fun a => (N'.ratio v i b q a).map e.F
  obtain ⟨a, descends⟩ := H h (gentle _ σ h) (N ⋙ GrMod.mapCoefficientsFunctor 𝒜.deg e.F ⋙ (c.axes 𝒜).of e.R) T ρ
    (fun v => ⟨Finset.sum_eq_zero fun _ _ => ENNReal.tsum_eq_zero.2 fun j => cohomologyLength_of_obj_eq_zero _ _ (.inl j.2),
      (sum v).trans_ne (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top)⟩)
    (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) ((sum _).trans_le (Finset.sum_le_sum fun d l => by
      rw [Finset.mem_Icc] at l
      lift d to ℕ using by omega
      rw [natCast_zsmul]; exact ENNReal.ofReal_le_ofReal (N'.size d (by omega))))) N'.disjoint N'.card root fun i u v f q d ⟨_, _⟩ => by
        have l : 0 ≤ d := by omega
        have := fun v => sat v d l
        have rk := (hrank_of_map_eq_imageLength (𝔸 := (c.axes 𝒜)) ((GrMod.mapCoefficientsFunctor 𝒜.deg e.F).map (N.map f)) (d • (c.axes 𝒜).h)).trans (e.erank_map _)
        refine congr($(hl u d l) + $(hl v d l)).trans_le (le_of_le_of_eq ?_ congr(2 * $rk + _).symm)
        lift d to ℕ using by omega
        rw [natCast_zsmul, ← ENNReal.ofReal_add (len_nonneg _) (len_nonneg _), two_mul]
        grw [← ENNReal.ofReal_add_le, ← ENNReal.ofReal_add_le]
        exact ENNReal.ofReal_le_ofReal (by linarith [N'.near i u v f q d (by omega), isoError_eq ((N.map f).app (d • (c.axes 𝒜).h))])
  refine ⟨a.A, _, ext_cone a.j, descends, fun y hy poles x => off_cutoff c h h' (N := N.obj corner) a (N'.saturated _) hy poles b₀.ge small,
    fun g hg f inv => a.isIso_times (gentle _ σ h) (fun i => (root corner i true rfl).isIso) hg ?_⟩
  have : IsIso ((toTwistF 𝒜.deg _ f g).app ((N.obj corner).map e.F)) := (GrMod.isIso_iff _).2 fun a =>
    have := inv a _ (add_comm g a); e.F.map_isIso ((N.obj corner).act a (a + g) f)
  exact IsIso.of_isIso_fac_right ((c.axes 𝒜).toTwist_of e.R f (g := g) ((N.obj corner).map e.F))

end ArthurParameters.Tower
