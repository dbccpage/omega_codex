import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.DevissageCocycles
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.FarCharacters
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable [HasQuad K] {t : Bool} {G : Germ K C t} {V : ContinuousWeilRep K C ν} {U : ContinuousWeilRep K C n} {U' : ContinuousWeilRep K C n'} {X : Matrix n ν C} {Y : Matrix n' n C} {δ χ : Kˣ →ₜ* Cˣ}

theorem IsShortExactSequence.twist (s : IsShortExactSequence V U U' X Y) (δ) : IsShortExactSequence (twist V δ) (twist U δ) (twist U' δ) X Y :=
  ⟨(LinearDevissage.fst s).twist δ, (LinearDevissage.snd s).twist δ, s.inj, s.exact, s.surj⟩
theorem IsShortExactSequence.solv {P} (s : IsShortExactSequence V U U' X Y) (a : Solv V P) (b : Solv U' P) : Solv U P := LinearDevissage.solv_ext s a b
theorem IsAlg.twist {m} (a : IsAlg U) (h : OfType δ m) : IsAlg (twist U δ) := by
  obtain ⟨W, X, u, ⟨b, t, d⟩, e⟩ := a
  refine ⟨LocalAtP.twist W δ, X, u, ⟨b, fun w i j l => by simp [t w l], fun i => ?_⟩, LinearDevissage.Hom.twist e δ⟩
  obtain ⟨η, ⟨_, k⟩, e⟩ := d i
  exact ⟨δ * η, ⟨_, LinearDevissage.ofType_mul h k⟩, fun w => congrArg ((δ (recip w) : C) * ·) (e w)⟩
theorem OfType.wt_eq {m} (h : OfType δ m) (σ) : wt δ σ = (m σ : C) :=
  (wt_congr (((Units.continuous_val.tendsto (1 : Kˣ)).eventually (eventually_norm_sub_lt (1 : K) one_pos)).mono
    fun u k => LinearDevissage.ofType_iff.1 h u (ArtinSoluble.L.Pow.norm_of_sub_one k)) σ).trans (Sen.wt_xz m)
theorem IsOrd.solv {V : MatRep K.fixingSubgroup ν C} {h} (o : IsOrd V h) {W : ContinuousWeilRep K C ν} (e : ∀ w, W w = V (weilToGalois w)) :
    Solv W fun δ => ∃ i, OfType δ fun _ => h i := by
  have inj : Function.Injective h := fun i j e => by_contra fun ne => by simpa [e] using o.gap ne
  refine ⟨W, 1, isUnit_one, ⟨⟨_, neg_injective.comp inj⟩, fun w i j l => e w ▸ o.tri _ _ _ (neg_lt_neg_iff.1 l), fun i => ?_⟩, by simp⟩
  let f : K.fixingSubgroup →* C := ⟨⟨(V · i i), by simp⟩, fun a b => by
    simp only [map_mul, Matrix.mul_apply]
    exact Fintype.sum_eq_single i fun j ne => by rcases (inj.ne ne).lt_or_gt with l | l <;> simp [o.tri _ _ _ l]⟩
  have c : Continuous f := o.cont.matrix_elem i i
  refine ⟨onUnits ⟨f.toHomUnits, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩, ⟨i, recip_surjective.forall.2 fun w u => ?_⟩,
    fun w => by rw [onUnits_recip, e]; rfl⟩
  rw [onUnits_recip]
  refine (o.wt w (by rwa [← BlockBundleRank.ord_recip, BlockBundleRank.ord_eq_zero]) i).trans ?_
  simp [nrm, mono, Finset.prod_zpow]
theorem Def.solv_on [Module.Finite C S] [IsLocalRing S] {D : Def K C S ν} {P} (a : Solv D.res P) (μ : S →ₐ[C] Matrix ι ι C) :
    Solv (D.on μ) P := by
  induction e : Fintype.card ι generalizing ι with
  | zero => have := Fintype.card_eq_zero_iff.1 e; exact LinearDevissage.solv_empty
  | succ k ih => obtain ⟨μ', x, y, s⟩ := exists_small D.r μ e; exact s.isShortExactSequence_of_small.solv a (ih _ (by simp))

variable (hp : p ≠ 2)
include hp

theorem Solv.cob_injective (a : Solv U fun η => AvoidsH0Collisions (η * δ)) : Function.Injective (cob (twist U δ)) :=
  LinearDevissage.solv_ind (fun _ _ _ U => Function.Injective (cob (twist U δ))) a (fun _ _ _ _ _ => Function.injective_of_subsingleton _)
    fun _ _ _ _ _ _ _ _ _ _ _ s h _ => LinearDevissage.cob_injective (s.twist δ) (by rw [LinearDevissage.twist_ofChar]; exact AvoidsH0Collisions.cob_injective hp h)

variable (K) in
theorem exists_isFar : ∃ c, ∀ (χ : Kˣ →ₜ* Cˣ) k, Near c χ → Level (2 * k) χ → IsFar χ := LinearDevissage.exists_far K hp

theorem IsFar.avoids {m} (f : IsFar χ) (h : OfType δ m) : Off (δ * χ) ∧ ∀ m, Avoids (δ * χ) (mono m) := by
  have a (k) : Avoids (δ * χ) (mono k) := BlockBundleRank.avoids0.2 fun e => LinearDevissage.not_ofType (m' := k) f h fun u _ => by rw [e, BlockBundleRank.X_val]
  refine ⟨⟨fun k _ => a k, fun k _ => BlockBundleRank.avoids2.2 fun e => LinearDevissage.not_ofType (m' := k) f h fun u n => ?_⟩, a⟩
  rw [e, BlockBundleRank.mul_val, BlockBundleRank.X_val, BlockBundleRank.Abs_val, absK, ← BlockBundleRank.ord, BlockBundleRank.ord_eq_zero.2 n]; simp
theorem IsAlg.cut (a : IsAlg U) (f : IsFar χ) : Cut (LocalAtP.twist U χ) 0 :=
  LinearDevissage.solv_ind (fun _ _ _ U => Cut (LocalAtP.twist U χ) 0) a
    (fun _ _ _ _ _ _ => ⟨Function.injective_of_subsingleton _, fun _ _ => ⟨0, Subsingleton.elim _ _⟩⟩)
    fun _ _ _ _ _ _ _ _ _ _ _ s ⟨_, h⟩ _ => LinearDevissage.cut (s.twist χ) (by rw [LinearDevissage.twist_ofChar]; exact (f _ _ h).1)
theorem IsAlg.rank_pos (a : IsAlg U) (f : IsFar χ) :
    Module.rank C (pos (LocalAtP.twist U χ) 0 t) = ((cmType K t).card * Fintype.card n : ℕ) := by
  refine LinearDevissage.solv_ind (fun n _ _ U => Module.rank C (pos (LocalAtP.twist U χ) 0 t) = ((cmType K t).card * Fintype.card n : ℕ)) a (fun n _ _ _ U => ?_) ?_
  · have : Subsingleton (Coh (LocalAtP.twist U χ)) := Function.Surjective.subsingleton (f := cls _) fun x => x.exists_cls.imp fun _ => And.right
    simp
  rintro n m _ _ _ _ U U' δ X Y s ⟨k, h⟩ b ih
  replace s := s.twist χ
  rw [LinearDevissage.twist_ofChar] at s
  have := (f.avoids hp h).1.2.finite hp
  rw [LinearDevissage.rank_pos hp s (f _ _ h).1 (IsAlg.cut hp b f), ih, ← Module.finrank_eq_rank, (f _ _ h).2, LinearDevissage.card s, Fintype.card_unit, mul_add_one, Nat.cast_add]

theorem IsShortExactSequence.inPos_iff (s : IsShortExactSequence V U U' X Y) (a : IsAlg V) (b : IsAlg U') (c) : G.InPos U (app X c) ↔ G.InPos V c := by
  refine ⟨fun h => ?_, (LinearDevissage.fst s).inPos⟩
  have m : c ∈ Z1 (G.rep V) := LinearDevissage.mem_of_emb ((LinearDevissage.fst s).rep G) (LinearDevissage.exact_map s _).1 (LinearDevissage.app_eq (X := X) c ▸ h.1)
  refine ⟨m, fun f far => ?_⟩
  have s' : IsShortExactSequence (G.fib V f) (G.fib U f) (G.fib U' f) X Y := s.twist _
  have e := (LinearDevissage.fst s').cls (LinearDevissage.ev_mem m f)
  rw [← LinearDevissage.ev_app] at e
  have ca := a.cut hp (G.isFar f far)
  have cb := b.cut hp (G.isFar f far)
  obtain ⟨x, k, q⟩ := LinearDevissage.pos_lift (LinearDevissage.fst s') ca (LinearDevissage.cut s' ca cb) (h.2 f far) ⟨_, e⟩
  rwa [← LinearDevissage.mul_injective s' (BlockSummands.cob_inj cb) (q.trans e.symm)]

theorem Germ.inPos_polar (F : Frame K) {k : Emb p K → ℕ} (hk : ∀ σ ∉ cmType K t, k σ = 0) {x c}
    (e : cob (LocalAtP.twist (G.rep U) (Sen.xz G.R (k ·))⁻¹) x = Sen.lk G.R F k • c) : G.InPos U c := by
  have E := Sen.eigen_ellMonomial (R := G.R) (F := F) (k := k) hp
  have a : IsPeriod (.diagonal fun _ : n => Sen.lk G.R F k) (G.rep U) (LocalAtP.twist (G.rep U) (Sen.xz G.R (k ·))⁻¹) := fun w i j => by
    simp only [Matrix.diagonal_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, E.smul, smul_smul]
    congr 1; rw [mul_comm]; exact (Units.mul_inv_cancel_left _ _).symm
  have d : (Matrix.diagonal fun _ : n => Sen.lk G.R F k).mulVec = Pi.map fun _ => (Sen.lk G.R F k * ·) := funext₂ (Matrix.mulVec_diagonal _)
  replace e : _ = fun w => (Matrix.diagonal fun _ : n => Sen.lk G.R F k) *ᵥ c w := e.trans (by rw [d]; rfl)
  have m : c ∈ Z1 (G.rep U) := LinearDevissage.mem_of_emb a (d ▸ .piMap fun _ => E.emb) (e ▸ cob_mem _ x)
  have h : cls _ c ∈ pos (G.rep U) 0 t := BlockSummands.mem_pos.2 fun j hj => by
    refine BlockSummands.mem_dies_of_period_mul_mem a ?_ (by rw [a.mul_cls m, (cls_eq_zero (a.mem m)).2 ⟨x, e⟩]; exact zero_mem _)
    simp only [Matrix.diagonal_map (map_zero _), Matrix.isUnit_diagonal, Pi.isUnit_iff, Sen.lk, map_prod, map_pow, IsUnit.prod_univ_iff]
    intro _ σ
    by_cases h : σ ∈ cmType K t
    · exact (F.isUnit_ann hp (hj.trans (Eq.symm (by simpa [cmType] using h)))).pow _
    · simp [hk σ h]
  refine LinearDevissage.inPos_iff.2 ⟨m, fun f far => ?_⟩
  simpa only [add_zero] using (LinearDevissage.over_fib U G f).map_pos (M := 1) (e := 0) (by simpa using G.bdd f far) h

end ArtinAllFields.EF.LocalAtP
