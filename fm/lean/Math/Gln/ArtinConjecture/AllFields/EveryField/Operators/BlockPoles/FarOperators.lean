import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.BoundedBoundary
noncomputable section
open scoped Classical ArtinAllFields.Cx.Lc
namespace ArtinAllFields.EF.Op.BlockPoles
open CategoryTheory MonoidalCategory Ch _root_.ArtinAllFields.Cx Sh
variable {p N b : ℕ} [Fact p.Prime] {K R ι : Type} [Field K] [NumberField K] [CommRing R] [IsSt p R] [Fintype ι] (X : Side p K) {u : R} {π : RepCochainComplex R (GA K N)}

open Filter Topology
set_option linter.unusedSectionVars false

theorem deep_mem {O : Set (GA K N)} (h : O ∈ 𝓝 1) : ∀ᶠ n in atTop, ∀ u ∈ cong (p ^ n) K N, part (wild p K) u ∈ O := by
  obtain ⟨q, ne, le⟩ := Lc.hasBasis_cong.mem_iff.1 h
  have := NeZero.mk ne
  have hp : p.Prime := Fact.out
  obtain ⟨e, m, nd, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd ne p hp.ne_one
  refine (eventually_ge_atTop e).mono fun n l u hu => le (Lc.mem_cong_of_local fun v => ?_)
  by_cases w : v ∈ wild p K
  · have : v.valuation K m = 1 := (v.valuation_eq_one_iff_notMem (K := K) (r := (m : NumberField.RingOfIntegers K))).2
      (Ideal.IsPrime.notMem_of_isCoprime_of_mem (hp.coprime_iff_not_dvd.2 nd).cast w)
    exact ⟨_, by simpa [eq, this] using pow_le_pow_right_of_le_one' (v.valuation_le_one (K := K) (p : NumberField.RingOfIntegers K)) l, u, hu, by simp [w]⟩
  · exact ⟨_, le_rfl, 1, one_mem _, by simp [w]⟩

variable {V : Rep.{0} R (GA K N)}

theorem small_bdd (h : IsAt (wild p K) V) {C} (c : IsCompact C) {W : Submodule R V} (fg : W.FG) : ∀ᶠ n in atTop, ∀ (t : TameModuleData p N K R) g (s : List (SubspaceFlagVertex K N)) q v w,
    (∀ j ∈ s, part (wild p K) (g⁻¹ * X.emb j.g) ∈ C) → V.ρ g⁻¹ v ∈ W → Small X n s (t.sec (V ⊗ t.V) (.single q (v ⊗ₜ w))) := by
  have cj {C O : Set (GA K N)} (c : IsCompact C) (o : O ∈ 𝓝 1) : ∀ᶠ u in 𝓝 1, ∀ x ∈ C, x * u * x⁻¹ ∈ O :=
    c.eventually_forall_of_forall_eventually fun x _ => Continuous.tendsto' (f := fun z : GA K N × GA K N => z.2 * z.1 * z.2⁻¹) (by fun_prop) (1, x) 1 (by simp) o
  filter_upwards [deep_mem (p := p) (cj c (fixes h fg)), deep_mem (p := p) (cj (c.inv.mul c) ((Lc.isOpen_cong (p := p)).mem_nhds (one_mem _)))]
    with n a b t g s q v w fr m j hj u wi cg
  refine ⟨fun j' hj' => ?_, t.sec_fix wi ?_ q w⟩
  · have e : part (wild p K) ((X.emb j'.g)⁻¹ * part (wild p K) u * X.emb j'.g) = (X.emb j'.g)⁻¹ * part (wild p K) u * X.emb j'.g :=
      Lc.ga_ext fun v => by by_cases w : v ∈ wild p K <;> simp [w]
    rw [← wi, ← e]
    simpa [mul_assoc, wi] using SetLike.mem_coe.1 (b _ cg _ (Set.mul_mem_mul (Set.inv_mem_inv.2 (fr j' hj')) (fr j hj)))
  · have := a _ cg _ (fr j hj) _ m
    rw [← map_inv _ (g⁻¹ * X.emb j.g), ← map_mul, ← map_mul, h.2] at this
    simpa using congr(V.ρ g $this)

namespace TameModuleData
variable (t : TameModuleData p N K R)

abbrev fn : Rep.{0} R (GA K N) ⥤ ArtinAllFields.OperatorCalculus.Cx R := tensorRight t.V ⋙ chains X t.S (idRel N R t.S) t.A

def vl (j) : ((t.fn X).obj V).X j →ₗ[R] (t.sys X V).Ch := X.valid_sys.isDifferentialGraded₂.val j

theorem vl_injective₂ (j) : Function.Injective (t.vl (V := V) X j) := X.valid_sys.isDifferentialGraded₂.val_injective
theorem tameValue_differential (j x) : t.vl X _ ((((t.fn X).obj V).d j (j + 1)).hom x) = d (t.vl X j x) := X.valid_sys.isDifferentialGraded₂.val_d rfl x

theorem exists_proj (h : IsAt (wild p K) V) : ∃ P : ∀ j, (t.sys X V).Ch →ₗ[R] ((t.fn X).obj V).X j, (∀ j x, P j (t.vl X j x) = x) ∧
    (∀ j x, P (j + 1) (d x) = (((t.fn X).obj V).d j _).hom (P j x)) ∧
    ∀ j s q v w, P j (t.gn X h s q v w) = 0 ∨ t.vl X j (P j (t.gn X h s q v w)) = t.gn X h s q v w := by
  have dg : IsDifferentialGraded R (t.sys X V).Ch := X.valid_sys.isDifferentialGraded₂
  have mem (s q v w) : ∃ n, t.gn X h s q v w ∈ DifferentialGrading.X n := ⟨s.length - 1, Sys.of_mem (by simp)⟩
  obtain ⟨P, e⟩ : ∃ P : ∀ j, (t.sys X V).Ch →ₗ[R] ((t.fn X).obj V).X j, ∀ j {n x}, x ∈ DifferentialGrading.X n → t.vl X j (P j x) = (if n = -j then 1 else 0 : R) • x := by
    refine ⟨fun j => ((t.sys X V).scale fun n => if n = -j then 1 else 0).codRestrict (dg.term j) fun x => ?_, fun j _ _ m => Sys.scale_apply _ m⟩
    refine t.generator_induction₂ X h (fun s q v w => ?_) (fun _ _ => by rw [map_add]; exact add_mem) x
    obtain ⟨n, m⟩ := mem s q v w
    rw [Sys.scale_apply _ m]; split_ifs with e
    · subst e; exact Submodule.smul_mem _ _ m
    · simp
  refine ⟨P, fun j x => t.vl_injective₂ X j ((e j (dg.val_mem x)).trans (by rw [if_pos rfl, one_smul]; rfl)), fun j x => ?_, fun j s q v w => ?_⟩
  · refine t.generator_induction₂ X h (fun s q v w => t.vl_injective₂ X _ ?_) (fun _ _ a b => by simp only [map_add, a, b]) x
    obtain ⟨n, m⟩ := mem s q v w
    rw [tameValue_differential, e _ m, e _ (dg.d_mem m), Sys.d_smul]
    simp only [show n - 1 = -(j + 1) ↔ n = -j by omega]
  · obtain ⟨n, m⟩ := mem s q v w
    rw [← map_eq_zero_iff _ (t.vl_injective₂ X j), e j m]; split_ifs <;> simp
end TameModuleData

abbrev tameOp (U : V ⟶ V) : onComplexes (tensorRight V) ⟶ onComplexes (tensorRight V) := NatTrans.mapHomologicalComplex ((tensoringRight _).map U) _

section
variable {I : Type 1} (τ : I → TameModuleData p N K R) (n : I → ℕ) (U : ∀ i, ι → ((τ i).V ⟶ (τ i).V))

def bornAt (h : IsAt (wild p K) V) (j) : Born R fun i => (((τ i).fn X).obj V).X j := (born X h τ).comap fun i => (τ i).vl X j

theorem maps_at {V'} (h : IsAt (wild p K) V) (h') (f : V ⟶ V') (j) : (bornAt X τ h j).Maps (bornAt X τ h' j) fun i => ((((τ i).fn X).map f).f j).hom :=
  fun _ x m => (maps_mp X h h' τ f m).of fun i a => (ExactFreeChains.val_chMap X (f ▷ (τ i).V) j (x i a)).symm

theorem Thick.fills {V'} (T : Thick p V') (h : IsAt (wild p K) V) (f : V ⟶ V') (g : V' ⟶ V) :
    Fills (bornAt X τ h) fun i j => ((((τ i).fn X).map (f ≫ g)).f j).hom := fun j A x bd => by
  obtain ⟨h', F⟩ := T.fill X τ
  choose P e₁ e₂ e₃ using fun i => (τ i).exists_proj X h'
  have : (born X h' τ).P _ := maps_at X τ h h' f _ bd
  obtain ⟨y, c⟩ := F (fun i a => (τ i).vl X _ (((((τ i).fn X).map f).f _).hom (x i a))) (this.of fun i a => by rw [← TameModuleData.tameValue_differential, comm_apply])
  have c : (bornAt X τ h' (j + 1)).P fun i a => P i _ _ := maps X h' h' τ (fun i => (τ i).vl X (j + 1) ∘ₗ P i _) (fun C W c f => ⟨C, W, c, f, fun i g s q v w a b => by
    rcases e₃ i (j + 1) s q v w with e | e <;> rw [LinearMap.comp_apply, e]
    exacts [zero_mem _, generator_mem_bdd g a b]⟩) c
  refine ⟨fun i a => ((((τ i).fn X).map g).f _).hom (P i _ (y i a)), (maps_at X τ h' h g _ c).of fun i a => ?_⟩
  simp only [map_sub, e₁, e₂, comm_apply, Functor.map_comp]; rfl

theorem IsFiniteTypeUpTo.family (h : IsFiniteTypeUpTo p u b π) (s : I → ι → R) (T : ∀ i, Oper N R X (τ i).S) (far : ∀ i, IsFar (n i) (T i))
    (c : ∀ i a a', tameOp (U i a) ≫ tameOp (U i a') = tameOp (U i a') ≫ tameOp (U i a)) (j : ℤ) :
    ∀ᶠ i in atTop.comap n, ArtinAllFields.OperatorCalculus.RankAt (.id R) (u ^ ((2 * b + 1) * 2 ^ Fintype.card ι * (b + 1 - j).toNat) •
      (totMap ((T i).nat (idRel N R (τ i).S) (τ i).A)).app (kos.obj ((Kos.ofNat (fun a => tameOp (U i a)) (c i) (s i)).obj π))) j 0 := by
  choose z ht kill using fun i => far i _ (τ i).hA
  have at_ (k) : IsAt (wild p K) (π.X k) := ⟨(h.mod k).1, (h.mod k).3⟩
  let Z (i) := (Kos.ofNat (fun a => tameOp (U i a)) (c i) (s i)).obj π
  obtain ⟨U', eU⟩ : ∃ U' : ι → ∀ i, (τ i).V ⟶ (τ i).V, ∀ k i, (Z i).U k = (tameOp (U' k i)).app π :=
    ⟨fun k i => U i k - s i k • 𝟙 _, fun k i => HomologicalComplex.hom_ext _ _ fun a => by
      change _ = (tensorLeft (π.X a)).map (U i k - s i k • 𝟙 _)
      rw [Functor.map_sub, Functor.map_smul, (tensorLeft _).map_id]; rfl⟩
  have base := exists_isBoundedChainControl_total (𝓛 := atTop.comap n) (u := u) π (fun i => (τ i).fn X) h.within (fun k i => Functor.whiskerRight ((tensoringRight _).map (U' k i)) _)
    (fun i => Functor.whiskerLeft _ (z i)) (fun a => bornAt X τ (at_ a)) (fun a => ⟨?d, fun k j A x m => ?op, @fun j A x ⟨C, W, cp, fg, m⟩ => ?kill, fun i j => ?proj,
      fun i j l => @ModuleCat.isZero_of_subsingleton _ _ _ (ExactFreeChains.nonpos X _ j l)⟩) (maps_at X τ _ _) fun a =>
      have ⟨V, th, f, g, α, β, e⟩ := h.slope a; ⟨_, α, β, e, th.fills X τ _ f g⟩
  case d => rintro j _ rfl A x m; exact (maps_d X (at_ a) τ m).of fun _ _ => (TameModuleData.tameValue_differential ..).symm
  case op =>
    refine (maps X (at_ a) (at_ a) τ (fun i => (τ i).mp X (_ ◁ U' k i)) (fun C W c f => ⟨C, W, c, f, fun i g s q v w fr b => ?_⟩) m).of
      fun i t => (ExactFreeChains.val_chMap X (π.X a ◁ U' k i) j (x i t)).symm
    rw [TameModuleData.map_generator X _ _ (at_ a) (v' := v) (w' := (U' k i).hom w) _ _ _ rfl]; exact generator_mem_bdd g fr b
  case kill =>
    filter_upwards [(small_bdd X (at_ a) cp fg).comap n] with i sm t
    obtain ⟨P, e₁, -, e₃⟩ := (τ i).exists_proj X (at_ a)
    rw [← e₁ j (x i t), ← LinearMap.comp_apply, ← LinearMap.mem_ker]
    refine Submodule.span_le.2 ?_ (m i t)
    rintro _ ⟨g, s, q, v, w, fr, mv, rfl⟩
    exact (e₃ j s q v w).elim (LinearMap.ker_le_ker_comp _ _ ·) (kill i _ j _ s _ ((τ i).sec_mem (at_ a) _) (sm _ g s q v w fr mv))
  case proj =>
    have := (h.mod a).free
    have := (τ i).mod.free
    have : Module.Free R ((((τ i).fn X).obj (π.X a)).X j) :=
      (ExactFreeChains.isEx_id X).free _ ⟨((τ i).isAt (at_ a)).1, Module.Free.tensor, ((τ i).isAt (at_ a)).2⟩ j
    infer_instance
  have all (l : List ι) : ∃ B, IsBoundedChainControl (atTop.comap n) b (fun k i => (tot _).map (((Kos.cones l).obj (Z i)).U k)) (fun i => (totMap (z i)).app _) B ∧
      Fills B fun _ _ => (u ^ ((2 * b + 1) * 2 ^ l.length) • ·) := by
    induction l with
    | nil => simp only [show ∀ k i, ((Kos.cones []).obj (Z i)).U k = _ from eU, List.length_nil, pow_zero, mul_one]; exact base
    | cons k l ih =>
      obtain ⟨B, c, f⟩ := ih
      rw [List.length_cons, pow_succ, ← mul_assoc, pow_mul]
      exact c.cone f (k := k) (fun i => (AsCone.std _).tot _) (fun _ i => (AsCone.std_hom (Kos.comm ..)).tot _) fun i => AsCone.hom_totMap _ (z i)
  obtain ⟨B, ct, f⟩ := all Finset.univ.toList
  refine (ct.null f j).mono fun i e => ?_
  rw [← pow_mul, Finset.length_toList] at e
  have key {Y : ArtinAllFields.OperatorCalculus.Cx R} {f g : Y ⟶ Y} {u : R} (H : Homotopy f g) : (∃ α β, u • g.f j = α ≫ Y.d (j - 1) j + Y.d j (j + 1) ≫ β) → ArtinAllFields.OperatorCalculus.RankAt (.id R) (u • f) j 0 := by
    refine fun ⟨α, β, e⟩ => ⟨1, isUnit_one, α + u • H.hom _ _, β + u • H.hom _ _, 0, 0, (congrArg (· ∈ _) ?_).mpr (zero_mem _)⟩
    have := H.comm j
    rw [dNext_eq (i' := j + 1) _ rfl, prevD_eq (j' := j - 1) _ (by simp)] at this
    simp [this, e]; abel
  exact key ((ht i).tot _).some e
end

theorem IsFiniteTypeUpTo.null (h : IsFiniteTypeUpTo p u b π) {A} (hA : A = ∅ ∨ A = .univ) (j : ℤ) : ∃ n, ∀ S, IsLev p S → ∀ V : Rep.{0} R (GA K N), IsMod (S \ wild p K) V →
    ∀ (U : ι → (V ⟶ V)) c (s : ι → R) (T : Oper N R X S), IsFar n T → ArtinAllFields.OperatorCalculus.RankAt (.id R) (u ^ ((2 * b + 1) * 2 ^ Fintype.card ι * (b + 1 - j).toNat) •
      (totMap (T.nat (idRel N R S) A)).app (kos.obj ((Kos.ofNat (Φ := onComplexes (tensorRight V))
        (fun a => NatTrans.mapHomologicalComplex ((tensoringRight _).map (U a)) _) c s).obj π))) j 0 := by
  let I := {x : ℕ × Σ t : TameModuleData p N K R, (ι → (t.V ⟶ t.V)) × (ι → R) × Oper N R X t.S //
    IsFar x.1 x.2.2.2.2 ∧ ∀ a a', tameOp (x.2.2.1 a) ≫ tameOp (x.2.2.1 a') = tameOp (x.2.2.1 a') ≫ tameOp (x.2.2.1 a)}
  obtain ⟨n, H⟩ := (eventually_comap.1 (h.family X (fun i : I => i.1.2.1) (·.1.1) (·.1.2.2.1) (·.1.2.2.2.1) (·.1.2.2.2.2) (·.2.1) (·.2.2) j)).exists
  exact ⟨n, fun S lev V md U c s T far => H ⟨⟨n, ⟨S, A, V, lev.wild, hA, md⟩, U, s, T⟩, far, c⟩ rfl⟩

end ArtinAllFields.EF.Op.BlockPoles
