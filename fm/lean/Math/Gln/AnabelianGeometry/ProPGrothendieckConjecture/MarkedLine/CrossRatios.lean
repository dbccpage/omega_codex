import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.PlacesOverRationalPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Main

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
section
variable {Q : Type} [Group Q] {c d e : Q → Q}
theorem io_self (c : Q → Q) : DifferByInner c c := ⟨1, by simp⟩
theorem DifferByInner.symm : DifferByInner c d → DifferByInner d c := fun ⟨q, h⟩ => ⟨q⁻¹, fun y => by rw [h]; group⟩
theorem DifferByInner.trans : DifferByInner c d → DifferByInner d e → DifferByInner c e := fun ⟨q, h⟩ ⟨r, g⟩ => ⟨r * q, fun y => by rw [g, h]; group⟩
variable {p : ℕ} [Fact p.Prime] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q} {k κ : Type} [Field k] [Field κ] [Algebra k κ]
theorem MarkedOuterAction.io (A : MarkedOuterAction p x k κ) {e f} (h : A.π e = A.π f) : DifferByInner (A.ρ e) (A.ρ f) := let ⟨q, o⟩ := A.inn (f * e⁻¹) (by simp [h]); ⟨q, fun y => by simpa using o (A.ρ e y)⟩
theorem hasKummerValue_unique {ζ r : ℕ → κ} (h : IsCompatiblePrimitiveRootSystem₄ p ζ) (r0 : ∀ m, r m ≠ 0) {t u σ} (a : Km p ζ t σ r) (b : Km p ζ u σ r) : t = u := PadicInt.ext_of_toZModPow.1 fun m =>
  ZMod.val_injective _ ((h m).1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (mul_right_cancel₀ (r0 m) ((a m).symm.trans (b m))))
omit [Fact p.Prime] in
theorem IsCompatiblePrimitiveRootSystem₄.map {κ' : Type} [Field κ'] (f : κ →+* κ') {ζ : ℕ → κ} (h : IsCompatiblePrimitiveRootSystem₄ p ζ) : IsCompatiblePrimitiveRootSystem₄ p fun m => f (ζ m) := fun m => ⟨(h m).1.map_of_injective f.injective, by rw [← map_pow, (h m).2]⟩
end
section
variable {R : Type} [Field R] {n : ℕ} (u v w : Fin n)
def dt (P : Fin n → R × R) (i j : Fin n) : R := (P i).1 * (P j).2 - (P j).1 * (P i).2
def pt (b : Fin n → R) (i : Fin n) : R × R := if i = u then (1, 0) else (cr b w i v u, 1)
variable {u v w} {b : Fin n → R} (h : Function.Injective b)
include h
theorem crossRatio_ne_zero_of_markIndicesDistinct {i i' j k} (o : MarkIndicesDistinct i i' j k) : cr b i i' j k ≠ 0 := by
  have := fun {i j} (e : i ≠ j) => sub_ne_zero.2 (h.ne e)
  exact div_ne_zero (mul_ne_zero (this o.2.2.1) (this o.2.1)) (mul_ne_zero (this o.2.2.2) (this o.1))
theorem cross_ratio_moebius_identity (a : v ≠ u) (c : w ≠ u) (d : w ≠ v) : (∀ i j, i ≠ j → dt (pt u v w b) i j ≠ 0) ∧
    ∀ i i' j k, MarkIndicesDistinct i i' j k → cr b i i' j k * (dt (pt u v w b) i' k * dt (pt u v w b) i j) = dt (pt u v w b) i' j * dt (pt u v w b) i k := by
  have z := fun {i j} (e : i ≠ j) => sub_ne_zero.2 (h.ne e)
  have := z a; have := z c; have := z d
  obtain ⟨g, C, g0, C0, e⟩ : ∃ (g : Fin n → R) (C : R), (∀ i, g i ≠ 0) ∧ C ≠ 0 ∧ ∀ i j, dt (pt u v w b) i j = g i * g j * C * (b i - b j) := by
    refine ⟨fun i => if i = u then -((b w - b u) / (b w - b v) * (b v - b u))⁻¹ else (b i - b u)⁻¹, (b w - b u) / (b w - b v) * (b v - b u), fun i => ?_, by simp [*], fun i j => ?_⟩
    · by_cases o : i = u <;> simp [*]
    by_cases o : i = u <;> by_cases r : j = u <;> simp only [dt, pt, cr, o, r, if_true, if_false]
    · simp
    · have := z r; field_simp; ring
    · have := z o; field_simp; ring
    · have := z o; have := z r; field_simp; ring
  refine ⟨fun i j o => by simp [*, z o], fun i i' j k o => ?_⟩
  have := z o.1; have := z o.2.2.2
  simp only [e, cr]; field_simp
end
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {V : ValuationSubring Ω}
variable (V) in
def HasValueAtPlace₄ (f : Ω) (c : K) : Prop := V.valuation (f - algebraMap K Ω c) < 1
theorem hasValueAtPlace_algebraMap_const (c : K) : HasValueAtPlace₄ V (algebraMap K Ω c) c := by simp [HasValueAtPlace₄]
variable {f g : Ω} {c d : K}
theorem HasValueAtPlace₄.sub (a : HasValueAtPlace₄ V f c) (b : HasValueAtPlace₄ V g d) : HasValueAtPlace₄ V (f - g) (c - d) := by
  rw [HasValueAtPlace₄, (algebraMap K Ω).map_sub, sub_sub_sub_comm]; exact V.valuation.map_sub_lt a b
variable (h : IsPlaceTrivialOnConstants K V)
include h
theorem HasValueAtPlace₄.le (a : HasValueAtPlace₄ V f c) : V.valuation f ≤ 1 := by
  simpa using V.valuation.map_add_le (le_of_lt a) (V.valuation_le_one ⟨_, h.2 _ (isAlgebraic_algebraMap c)⟩)
theorem HasValueAtPlace₄.mul (a : HasValueAtPlace₄ V f c) (b : HasValueAtPlace₄ V g d) : HasValueAtPlace₄ V (f * g) (c * d) := by
  rw [HasValueAtPlace₄, show f * g - algebraMap K Ω (c * d) = (f - algebraMap K Ω c) * g + (g - algebraMap K Ω d) * algebraMap K Ω c by rw [map_mul]; ring]
  exact V.valuation.map_add_lt (by rw [map_mul]; exact mul_lt_one_of_lt_of_le a (b.le h)) (by rw [map_mul]; exact mul_lt_one_of_lt_of_le b ((hasValueAtPlace_algebraMap_const c).le h))
theorem HasValueAtPlace₄.uniq (a : HasValueAtPlace₄ V f c) (b : HasValueAtPlace₄ V f d) : c = d := sub_eq_zero.1 (HigherDimensionalSources.eq_zero_of_valuation_algebraMap_lt_one₂ (fun c => h.2 _ (isAlgebraic_algebraMap c)) (by simpa [HasValueAtPlace₄, -map_sub] using a.sub b))
theorem HasValueAtPlace₄.one (a : HasValueAtPlace₄ V f c) (o : c ≠ 0) : V.valuation f = 1 := (a.le h).eq_of_not_lt fun l => o (a.uniq h (by simpa [HasValueAtPlace₄] using l))
theorem HasValueAtPlace₄.div (a : HasValueAtPlace₄ V f (c * d)) (b : HasValueAtPlace₄ V g d) (o : d ≠ 0) : HasValueAtPlace₄ V (f / g) c := by
  have e := b.one h o
  rw [HasValueAtPlace₄, div_sub' (by rintro rfl; simp at e), map_div₀, e, div_one]
  simpa [HasValueAtPlace₄, mul_comm] using a.sub ((hasValueAtPlace_algebraMap_const c).mul h b)
end
end ProPGrothendieck.MarkedLine
end

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField Filter
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {n : ℕ} {x : Fin n → Q}
  (g1 : G1) (mk : IsProPPuncturedSphereGroup p x) (hP : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e)
section
include g1 mk hP
theorem kummerInvariant_eq_of_differByInner {i i' j k} (o : MarkIndicesDistinct i i' j k) {c : MulAut Q} {a d} (s : PreservesMarks p x c a) : DifferByInner c d → ka p x i i' j k d = ka p x i i' j k c := by
  rintro ⟨q, e⟩
  obtain ⟨g, l, -, -, t, h⟩ := g1 p Q n x mk hP
  obtain ⟨l, u⟩ := (l j k).exists
  rw [show d = (MulAut.conj q * c :) from funext e, (h i i' j k o).2.1 _ _ _ _ (t q) s, (h i i' j k o).1 _ 1 (fun _ => q) l (fun m => let ⟨_, e, a, b, _⟩ := (g (x m) 1).exists
    ⟨e, a, b, by simp [b, mul_assoc]⟩) u]
  simp
theorem ka_eq_zero_of_degenerate {i i' j k} (o : MarkIndicesDistinct i i' j k) {c : MulAut Q} {a} (s : PreservesMarks p x c a) (e : i = i' ∨ j = k ∨ DifferByInner id c) : ka p x i i' j k c = 0 := by
  obtain ⟨g, l, -, -, t, h⟩ := g1 p Q n x mk hP
  obtain ⟨u, w⟩ := s.2
  obtain rfl | rfl | e := e
  · obtain ⟨l, v⟩ := (l j k).exists
    rw [(h _ _ j k o).1 _ _ _ l w v, sub_self]
  · rw [(h _ _ _ _ o).1 _ _ _ 1 w ⟨continuous_const, by simp⟩]; simp
  have t := map_one (MulAut.conj (G := Q)) ▸ t 1
  simpa [kummerInvariant_eq_of_differByInner g1 mk hP o t e] using (h _ _ _ _ o).2.1 _ _ _ _ t t
theorem exists_cc_eq_ka {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} [Algebra.IsAlgebraic F Ω] (A : MarkedOuterAction p x F Ω) {i i' j k} (o : MarkIndicesDistinct i i' j k) :
    ∃ c, IsCyclotomicCocycle p c ∧ ∀ e, c (A.π e) = ka p x i i' j k (A.ρ e) := by
  obtain ⟨-, h1, h2⟩ := (g1 p Q n x mk hP).2.2.2.2.2 _ _ _ _ o
  obtain ⟨c, e⟩ : ∃ c : (Ω ≃ₐ[F] Ω) → ℤ_[p], ∀ e, c (A.π e) = ka p x i i' j k (A.ρ e) :=
    ⟨fun s => ka p x i i' j k (A.ρ (A.πs s).choose), fun e => kummerInvariant_eq_of_differByInner g1 mk hP o (A.st e) (A.io (A.πs _).choose_spec.symm)⟩
  exact ⟨c, ⟨(A.πc.isClosedMap.isQuotientMap A.πc A.πs).continuous_iff.2 ((h2 _ A.ρ (fun t => ⟨_, A.st t⟩) fun q => A.ρc.comp (.prodMk_left q)).congr fun t => (e t).symm),
    A.πs.forall₂.2 fun s t => by rw [← map_mul, e, e, e, map_mul, h1 _ _ _ _ (A.st s) (A.st t)]⟩, e⟩
end
variable {K Ω : Type} [NormedField K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {F : IntermediateField K Ω} {D : Set (ValuationSubring F)}
  {V : ℕ → ValuationSubring Ω} {W : ValuationSubring Ω} (cv : Cv F D) (lm : RationalPointsTendTo F D V W)
include cv lm
theorem exists_points_with_values_and_crossRatios [CharZero K] (dv : RationalPointDecomposition) (h3 : 3 ≤ n) {b : ℕ → Fin n → K} (hb : ∀ m, Function.Injective (b m)) {α : ∀ i i' j k, MarkIndicesDistinct i i' j k → F}
    (h : ∀ i i' j k o, ∀ᶠ m in hyperfilter ℕ, HasValueAtPlace₄ (V m) (α i i' j k o) (cr (b m) i i' j k)) : ∃ (a : Fin n → F) (m : ℕ), (∀ i, HasValueAtPlace₄ (V m) (a i) (b m i)) ∧ ∀ i i' j k o, cr a i i' j k = α i i' j k o := by
  classical
  have pl := fun m => (lm.1 m).1
  have z : ∀ f : F, (∀ᶠ m in hyperfilter ℕ, HasValueAtPlace₄ (V m) f (0 : K)) → f = 0 := fun f o => by_contra fun e => (((dv K Ω F D W cv).2.2 f e).preimage lm.2.2.1.injOn).notMem_hyperfilter
    (o.mono fun m l => ⟨fun c => (pl m).2 _ (isAlgebraic_algebraMap c), ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ f).2 (.inr (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ f.1).1 (by simpa [HasValueAtPlace₄] using l)).resolve_left (by simpa using e)))).ne⟩)
  obtain ⟨u, v, w, a1, a2, a3⟩ : ∃ u v w : Fin n, v ≠ u ∧ w ≠ u ∧ w ≠ v := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp⟩
  obtain ⟨y, y1, y2⟩ : ∃ y : Fin n → F, y v = 0 ∧ ∀ i ≠ u, ∀ᶠ m in hyperfilter ℕ, HasValueAtPlace₄ (V m) (y i) (cr (b m) w i v u) :=
    ⟨fun i => if o : MarkIndicesDistinct w i v u then α _ _ _ _ o else 0, dif_neg fun o => o.2.2.1 rfl, fun i e => by
      beta_reduce
      split_ifs with o
      · exact h _ _ _ _ o
      obtain rfl : i = v := by_contra fun r => o ⟨a3, a2, r, e⟩
      simp [HasValueAtPlace₄, cr]⟩
  have s := fun m {i j} (e : i ≠ j) => sub_ne_zero.2 ((hb m).ne e)
  have y3 : y w = 1 := sub_eq_zero.1 (z _ ((y2 w a2).mono fun m o => by simpa [HasValueAtPlace₄, cr, mul_comm, s m a2, s m a3] using o))
  obtain ⟨P, e⟩ : ∃ P : Fin n → F × F, P = fun i => if i = u then (1, 0) else (y i, 1) := ⟨_, rfl⟩
  have d : ∀ᶠ m in hyperfilter ℕ, ∀ i, HasValueAtPlace₄ (V m) (P i).1 (pt u v w (b m) i).1 ∧ HasValueAtPlace₄ (V m) (P i).2 (pt u v w (b m) i).2 := eventually_all.2 fun i => by
    by_cases o : i = u
    · simp [e, pt, o, HasValueAtPlace₄]
    exact (y2 i o).mono fun m l => by simpa [e, pt, o, HasValueAtPlace₄] using l
  obtain ⟨m, l⟩ := d.exists
  obtain ⟨B, r⟩ : ∃ B : Fin n → F, B = fun i => algebraMap K F (b m i) := ⟨_, rfl⟩
  have B1 : ∀ i, HasValueAtPlace₄ (V m) (B i) (b m i) := fun i => r ▸ hasValueAtPlace_algebraMap_const _
  have t := fun {i j} (e : i ≠ j) => sub_ne_zero.2 ((show Function.Injective B from r ▸ (algebraMap K F).injective.comp (hb m)).ne e)
  have := s m a1; have := s m a2; have := s m a3; have := t a1; have := t a2; have := t a3
  have q : ∀ i, (b m w - b m u) * (pt u v w (b m) i).2 - (b m w - b m v) * (pt u v w (b m) i).1 ≠ 0 ∧ b m v * (b m w - b m u) * (pt u v w (b m) i).2 - b m u * (b m w - b m v) * (pt u v w (b m) i).1 =
      b m i * ((b m w - b m u) * (pt u v w (b m) i).2 - (b m w - b m v) * (pt u v w (b m) i).1) := fun i => by
    by_cases o : i = u
    · simp [pt, -neg_sub, *]
    have := s m o
    simp only [pt, o, if_false, cr]
    exact ⟨ne_of_eq_of_ne (b := (b m w - b m u) * (b m v - b m u) / (b m i - b m u)) (by field_simp; ring) (by simp [*]), by field_simp; ring⟩
  have N := fun i => (((B1 w).sub (B1 u)).mul (pl m) (l i).2).sub (((B1 w).sub (B1 v)).mul (pl m) (l i).1)
  obtain ⟨a, f⟩ : ∃ a : Fin n → F, a = fun i => (B v * (B w - B u) * (P i).2 - B u * (B w - B v) * (P i).1) / ((B w - B u) * (P i).2 - (B w - B v) * (P i).1) := ⟨_, rfl⟩
  have A : ∀ i, HasValueAtPlace₄ (V m) (a i) (b m i) := fun i => f ▸ HasValueAtPlace₄.div (pl m) ((q i).2 ▸ (((B1 v).mul (pl m) ((B1 w).sub (B1 u))).mul (pl m) (l i).2).sub
    (((B1 u).mul (pl m) ((B1 w).sub (B1 v))).mul (pl m) (l i).1)) (N i) (q i).1
  have ai : Function.Injective a := fun i j o => hb m ((A i).uniq (pl m) (o ▸ A j))
  have g : pt u v w a = P := funext fun i => by
    by_cases o : i = u
    · simp [pt, e, o]
    have N0 : B w - B u - (B w - B v) * y i ≠ 0 := fun r => zero_ne_one ((congrArg (fun c : F => (V m).valuation c) r).trans (map_zero _) |>.symm.trans (by simpa [e, o] using (N i).one (pl m) (q i).1))
    have e1 : a u = B u := by simp [f, e, -neg_sub]; field_simp
    have e2 : a v = B v := by simp [f, e, a1, y1]; field_simp
    have e3 : a w = B w := by simp [f, e, a2, y3]; field_simp; ring
    have := sub_ne_zero.2 (ai.ne o)
    simp only [pt, e, o, if_false, cr, e2, e3, Prod.mk.injEq, and_true]
    rw [div_eq_iff (mul_ne_zero this ‹_›), e1]
    simp only [f, e, o, if_false, mul_one]
    field_simp; ring
  obtain ⟨m1, m2⟩ := g ▸ cross_ratio_moebius_identity ai a1 a2 a3
  refine ⟨a, m, A, fun i i' j k o => mul_right_cancel₀ (mul_ne_zero (m1 i' k o.2.2.2) (m1 i j o.1)) ((m2 _ _ _ _ o).trans (sub_eq_zero.1 (z _ ((d.and (h _ _ _ _ o)).mono fun m ⟨l, c⟩ => ?_))))⟩
  have E : ∀ i j, HasValueAtPlace₄ (V m) (dt P i j :) (dt (pt u v w (b m)) i j) := fun i j => ((l i).1.mul (pl m) (l j).2).sub ((l j).1.mul (pl m) (l i).2)
  exact sub_eq_zero.2 ((cross_ratio_moebius_identity (hb m) a1 a2 a3).2 _ _ _ _ o).symm ▸ ((E i' j).mul (pl m) (E i k)).sub (c.mul (pl m) ((E i' k).mul (pl m) (E i j)))
end ProPGrothendieck.MarkedLine
