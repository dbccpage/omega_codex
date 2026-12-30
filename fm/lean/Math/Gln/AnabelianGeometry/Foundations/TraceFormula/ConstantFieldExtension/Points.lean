import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.SumsInFreeVariables
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.Existence
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.PlaceDegreeDivides
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem iterate_ne_iff_ncard_range_eq {α : Type} (f : α → α) (v : α) {n : ℕ} (hn : 1 ≤ n) (h : f^[n] v = v) :
    (∀ b, 0 < b → b < n → f^[b] v ≠ v) ↔ (Set.range fun i => f^[i] v).ncard = n := by
  have hp : Function.IsPeriodicPt f n v := h
  have h0 := hp.minimalPeriod_pos hn
  have e : (Set.range fun i => f^[i] v) = (fun i => f^[i] v) '' Set.Iio (Function.minimalPeriod f v) := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, Nat.mod_lt i h0, Function.iterate_mod_minimalPeriod_eq⟩
  rw [e, Function.iterate_injOn_Iio_minimalPeriod.ncard_image, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  refine ⟨fun q => ?_, fun q b b0 bn hb => ?_⟩
  · by_contra ne
    exact q _ h0 (lt_of_le_of_ne (hp.minimalPeriod_le hn) ne) (Function.isPeriodicPt_minimalPeriod f v)
  · have := Function.IsPeriodicPt.minimalPeriod_le b0 hb
    omega

theorem mem_range_algebraMap_of_forall_place [Finite ka] (hF : B.IsFunField ka K) {a : K} (h : ∀ V : P ka K, a ∈ V.1) : a ∈ Set.range (algebraMap ka K) := by
  have hB := FunctionFieldLFunctionRoots.base_holds ka K hF
  have m : ∀ a : K, (∀ V : P ka K, a ∈ V.1) → a ∈ B.LSp (0 : B.HDiv ka K) := fun a h => Submodule.subset_span fun V t _ => by
    simpa using (V.1.valuation_le_one_iff _).2 (h V)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, m 1 fun V => one_mem _⟩ : B.LSp (0 : B.HDiv ka K)) (fun e => one_ne_zero (congrArg Subtype.val e))).1 hB.2.2.2.1 ⟨a, m a h⟩
  exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact congrArg Subtype.val hc⟩

theorem places_finset_nonempty {C : CoordinateChart K} {S : ValuationSubringSet K} (h : IsAdmissibleCurveCoordinates C ka S) {T : Finset (P ka K)} (hT : ∀ x, x ∈ T ↔ x.1 ∈ S) : T.Nonempty := by
  have := h.2.2.1
  by_contra ne
  have hS : ∀ x : P ka K, x.1 ∉ S := fun x q => ne ⟨x, (hT x).2 q⟩
  have hb : Algebra.adjoin ka (Set.range C.t) ≤ ⊥ := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact Algebra.mem_bot.2 (mem_range_algebraMap_of_forall_place h.2.2.2.1 fun V => (h.2.2.2.2.2.1 _ (hS V)).1 i))
  obtain ⟨V⟩ := FunctionFieldLFunctionRoots.nonempty_place_of_isFunField₂ (FunctionFieldLFunctionRoots.base_holds ka K h.2.2.2.1) h.2.2.2.1
  refine V.2.2 (eq_top_iff.2 fun a _ => (V.1.mem_or_inv_mem a).elim id fun q => ?_)
  obtain ⟨b, hb', c, hc, e1, e2⟩ := (h.2.2.2.2.2.1 _ (hS V)).2 _ q
  obtain ⟨b, rfl⟩ := Algebra.mem_bot.1 (hb hb')
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (hb hc)
  have c0 : algebraMap ka K c ≠ 0 := fun e => by simp [e] at e1
  have : a = algebraMap ka K (c / b) := by
    rw [map_div₀, ← e2]; field_simp
  rw [this]; exact V.2.1 _

theorem constantExtensionPoints_of_premises : E0 → PointsAreDegreeOnePlaces := by
  intro hE ka K _ _ _ C _ S T h hT
  have := h.2.2.1
  refine ⟨places_finset_nonempty h hT, fun n hn => exists_constantExtension_of_degree h.2.2.2.1 hn, fun X ι hX => ⟨range_cv_eq_fx h hX ι, fun z hz => ?_⟩⟩
  have co : ∀ z ∈ RationalChartPoints C S X.n, ∃ a : Fin C.m → X.kb, z = fun i => cv X ι (a i) := fun z hz => by
    have : ∀ i, z i ∈ Set.range (cv X ι) := fun i => range_cv_eq_fx h hX ι ▸ hz.2 i
    choose a ha using this
    exact ⟨a, (funext ha).symm⟩
  have th' : ∀ b (a : Fin C.m → X.kb), th C b (fun i => cv X ι (a i)) = fun i => cv X ι (a i ^ C.p ^ (C.f * b)) := fun b a => funext fun i => (cv_pow₃ ι _ _).symm
  have uq : ∀ {V W a}, HasCoordinateValuesAt C V a → HasCoordinateValuesAt (X := X) C W a → V = W := fun p q => place_eq_of_pt h hX ι ((point_iff_hasCoordinateValuesAt h hX ι _ _).2 p) ((point_iff_hasCoordinateValuesAt h hX ι _ _).2 q)
  have key : ∀ {V W a a'} b, HasCoordinateValuesAt C V a → HasCoordinateValuesAt (X := X) C W a' → (th C b (fun i => cv X ι (a i)) = (fun i => cv X ι (a' i)) ↔ (pl X)^[b] W = V) := fun {V W a a'} b p q => by
    rw [th']
    refine ⟨fun e => uq ((hasCoordinateValuesAt_pl_iterate_iff hE h hX b W a).2 ?_) p, fun e => ?_⟩
    · rwa [show (fun i => a i ^ C.p ^ (C.f * b)) = a' from funext fun i => constantEmbedding_injective₂ ι (congrFun e i)]
    · rw [hasCoordinateValuesAt_unique h hX q ((hasCoordinateValuesAt_pl_iterate_iff hE h hX b W a).1 (e ▸ p))]
  obtain ⟨a, rfl⟩ := co z hz
  obtain ⟨⟨s, hs, hsS⟩, -⟩ := hz
  obtain ⟨-, hn, -, -, -, -, E⟩ := hE ka K X ℚ 1 hX le_rfl
  refine ⟨?_, fun V x hV hx => ?_⟩
  · obtain ⟨x, hx⟩ := exists_place_below_eq h hs.1
    refine existsUnique_of_exists_of_unique ⟨⟨s.comap (ι : X.L →+* Cl K), fun c => FunctionFieldLFunctionRoots.mem_valuationSubring_of_pow_fixed _ (two_le_prime_pow_mul h hX) (by rw [← map_pow, const_pow_char_pow_eq_self h hX]), fun e => x.2.2 ?_⟩, s, hs, rfl⟩
      fun V W p q => place_eq_of_pt h hX ι p q
    rw [← hx, ← comap_comap_eq_below ι, e]; rfl
  have q := (point_iff_hasCoordinateValuesAt h hX ι _ _).1 hV
  obtain ⟨s', hs', e'⟩ := hV
  have hb : below s = x.1 := by rw [below_eq_of_ov h hs hs', ← comap_comap_eq_below ι, e']; exact hx
  have hd := deg_dvd_of_hasCoordinateValuesAt h hX q hx (hb ▸ hsS)
  obtain ⟨E1, E2, -⟩ := E x
  rw [Nat.gcd_eq_right hd] at E1 E2
  refine ⟨?_, fun t => hsS (hb ▸ (hT x).1 t), hd, fun W hW => ?_, ?_, fun Om _ A => sat_av_eq_psm h A _ hs hb, fun z' hz' W hW => ?_, fun W _ hW => uq (fun i => hW i _ rfl) q⟩
  · exact Nat.eq_of_mul_eq_mul_right (one_le_place_deg₃ h x) ((E2 V hx).1.trans (one_mul _).symm)
  · rw [th'] at hW
    exact (key 1 q ((point_iff_hasCoordinateValuesAt h hX ι _ _).1 hW)).1 (th' _ _)
  · have e : {W | liesOverPlace₄ X x W} = Set.range fun i => (pl X)^[i] V :=
      Set.ext fun W => ⟨(E2 V hx).2.2 W, fun ⟨i, hi⟩ => hi ▸ (ov_pl_iterate_iff hE hX i V x).2 hx⟩
    rw [← E1, e, ← iterate_ne_iff_ncard_range_eq _ V hn ((key _ q q).1 (by rw [th']; simp only [const_pow_char_pow_eq_self h hX]))]
    simp only [Prim, Ne, key _ q q]
  · obtain ⟨a', rfl⟩ := co z' hz'
    have q' := (point_iff_hasCoordinateValuesAt h hX ι _ _).1 hW
    simp only [Apart, Ne, key _ q q', ← not_exists]
    exact not_congr ⟨fun ⟨i, hi⟩ => (ov_pl_iterate_iff hE hX i W x).1 (hi ▸ hx), fun w => (E2 W w).2.2 V hx⟩

end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
