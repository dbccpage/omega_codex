import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Slices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Jets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.GenericLifting

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix Submodule Module Filter
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
section
variable {U V : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V] {Y : Fa p U}
omit [TopologicalSpace U] in
theorem mem_familySectionsAlong_iff {θ : U →* Br p V} {s} : s ∈ FamilySectionsAlong θ Y ↔ ∀ Ψ, vl Ψ ∘ s ∈ Y (pc (vl Ψ) θ) := ⟨fun h Ψ => (valueSpan_span (vl Ψ) _).trans_le (span_le.2 (by rintro _ ⟨_, m, rfl⟩; exact m Ψ)) (comp_mem_valueSpan _ h), fun h => subset_span h⟩
theorem sat_b (h : sat Y = Y) {ψ : Pt p U} (c : Continuous ψ) : TwistedCoboundaries ψ ≤ Y ψ ∧ Y ψ ≤ ContinuousTwistedCocycles ψ := h ▸ ⟨le_sup_left, sup_le (span_le.2 (Set.singleton_subset_iff.2 (mem_continuousTwistedCocycles_iff₂.2 ⟨c.sub continuous_const, fun a b => by simp; ring⟩)))
  (span_le.2 fun _ ⟨_, _, a, _, e⟩ => e ▸ a ψ c)⟩
theorem co_c {I : Type} (Ψ : ContinuousCharacterPoint p (I → U)) (i : I) : Continuous (co Ψ.1 i) := Ψ.2.comp (continuous_mulSingle (A := fun _ => U) i)
theorem specialize_prod_coordinate_characters {I : Type} (Ψ : ContinuousCharacterPoint p (I → U)) (T : Finset I) : pc (vl Ψ) (∏ i ∈ T, th p U i) = ∏ i ∈ T, co Ψ.1 i := MonoidHom.ext fun y => by simp only [MonoidHom.finsetProd_apply, MonoidHom.comp_apply, map_prod]; rfl
theorem pv_value_mt {I : Type} (Ψ : ContinuousCharacterPoint p (I → U)) (g D) : pv (vl Ψ) (mt (th p U ·) g D) = mt (co Ψ.1 ·) (vl Ψ ∘ g ·) D := funext (mt_map_ringHom _)
theorem hasNoInvariantMap_of_trivial_action {N : Set (U → U)} {ψ χ : Pt p U} {Y} (y : yk N ψ Y = Y) (h : ∀ k ∈ N, ∀ c ∈ ContinuousTwistedCocycles χ, c ∘ k - c ∈ TwistedCoboundaries χ) : HasNoInvariantMap N ψ χ Y := fun Γ a b w m => by
  obtain ⟨v, ⟨u, z⟩, e⟩ := (sup_le (c := (Γ ⊓ (TwistedCoboundaries χ).comap (.snd _ _ _)).map (.fst _ _ _)) (fun c u => (a c (y.le (mem_sup_left u))).elim fun z v => ⟨_, ⟨v, (b _ v).2.2.1 u⟩, rfl⟩) (span_le.2 (by
    rintro _ ⟨k, u, c, v, rfl⟩; exact (a c v).elim fun z v => ⟨_, ⟨sub_mem ((b _ v).2.2.2 k u) v, h k u z (b _ v).2.1⟩, rfl⟩))) (y.ge (b w m).1)
  exact (sub_mem_iff_left _ z).1 ((b _ (sub_mem m u)).2.2.1 (show w.1 - v.1 ∈ _ by rw [show v.1 = w.1 from e, sub_self]; exact zero_mem _))
end
variable (L : LayerData p) {I : Type} [Fintype I] {g : I → L.U → Br p (I → L.U)}
variable (g) in
def IsFactorSections : Prop := ∀ i Ψ, vl Ψ ∘ g i ∈ L.X (co Ψ.1 i) ∧ ∀ Ψ', co Ψ'.1 i = co Ψ.1 i → vl Ψ' ∘ g i = vl Ψ ∘ g i
instance : IsDomain (Br p (I → L.U)) := (boundedRingNoetherianFactorial_holds p _ (L.pk.2.2 I).1).2.1.1
instance : IsNoetherianRing (Br p (I → L.U)) := (boundedRingNoetherianFactorial_holds p _ (L.pk.2.2 I).1).1
instance : UniqueFactorizationMonoid (Br p (I → L.U)) := (boundedRingNoetherianFactorial_holds p _ (L.pk.2.2 I).1).2.1.2
instance : CompactSpace L.U := L.pk.1.1
theorem exists_Gs_value_comp_eq (av : AV') (P : ContinuousCharacterPoint p (I → L.U)) (t : P.1 ∈ FiniteOrderCharacters₂ p _) (c : I → L.U → ℂ_[p]) (m : ∀ i, c i ∈ L.X (co P.1 i) ∧ ∀ y, c i y ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p])) : ∃ g, IsFactorSections L g ∧ ∀ i, vl P ∘ g i = c i := by
  obtain ⟨f, _, _, -, -, w, -⟩ := L.pk.2.2 I
  let σ (i : I) (Ψ : ContinuousCharacterPoint p (I → L.U)) : ContinuousCharacterPoint p (I → L.U) := ⟨(co Ψ.1 i).comp (Pi.evalMonoidHom _ i), (co_c Ψ i).comp (continuous_apply i)⟩
  have e : ∀ i Ψ, co (σ i Ψ).1 i = co Ψ.1 i := fun i Ψ => MonoidHom.ext fun y => by simp [σ]
  choose s a b using fun i => (av p _ f (σ i P) (t.comp_continuous ((continuous_mulSingle i).comp (continuous_apply i)))).2 _ _ _ (((w _ L.gn.2.1 i _ rfl).2 _).1.ge (e i P ▸ (m i).1)) (m i).2
  choose φ u v using fun i y => exists_boundedFunction_eq_value (s i y)
  have q := fun i y => (boundedRingNoetherianFactorial_holds p _ f).2.2.2.2.2 (I → L.U) (fun z => Pi.mulSingle i (z i)) (fun Ψ => (co Ψ i).comp (Pi.evalMonoidHom _ i)) 1 (.const 1) ((continuous_mulSingle i).comp (continuous_apply i)) (fun _ _ => (mul_one _).symm) _ (u i y)
  have r : ∀ i Ψ, vl Ψ ∘ (fun y => bq (q i y)) = vl (σ i Ψ) ∘ s i := fun i Ψ => funext fun y => v i y (σ i Ψ)
  exact ⟨fun i y => bq (q i y), fun i Ψ => ⟨r i Ψ ▸ e i Ψ ▸ mem_familySectionsAlong_iff.1 (a i) (σ i Ψ), fun Ψ' h => by rw [r, r, show σ i Ψ' = σ i Ψ from Subtype.ext (congrArg (MonoidHom.comp · _) h)]⟩, fun i => (r i P).trans (b i)⟩
theorem LayerData.zk {A S : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [Fintype S] {ρ : L.U → Matrix S S A} {k} (m : k ∈ L.N) (e : ρ ∘ k = ρ) : ∀ b ∈ MatrixCocycles₃ ρ, b ∘ k ∈ MatrixCocycles₃ ρ := fun b z => by
  obtain ⟨c, ⟨κ, rfl, -⟩, -⟩ := L.gn.2.2.2.2.1 k m
  exact e ▸ comp_hom_mem_matrixCocycles κ.toMonoidHom c z
theorem LayerData.yk {ψ : Pt p L.U} (c : Continuous ψ) {k} (m : k ∈ L.N) : ∀ y ∈ L.Y ψ, y ∘ k ∈ L.Y ψ := fun y u => (sub_mem_iff_left _ u).1 (((L.gn.2.2.2.2.1 k m).2.2 ψ c).2.1 y ((sat_b L.gn.1 c).2 u))
theorem LayerData.two (si : ProductSliceStatement) {R : Pt p (I → L.U) → Prop} (h : HoldsOffThinSet R) : ∃ P : ContinuousCharacterPoint p (I → L.U), P.1 ∈ FiniteOrderCharacters₂ p _ ∧ ∀ S, P.1 ∈ S → HoldsOffThinSubset S R := by
  obtain ⟨φ, a, b, c⟩ := h
  obtain ⟨F, _, u, v⟩ := (si p _ L.pk.1 I ∅ 1 .univ (.const 1) (by simp)).1
  exact (u.and (v (φ · ≠ 0) ⟨φ, a, b, fun _ _ _ => id⟩)).exists.imp fun P o => ⟨o.1.1, fun S m => ⟨φ, a, ⟨_, m, P.2, o.2⟩, fun ψ _ => c ψ trivial⟩⟩
variable {L} (G : IsFactorSections L g)
include G
omit [Fintype I] in
theorem IsFactorSections.z (i) : g i ∈ ContinuousTwistedCocycles (th p L.U i) := zs_eq_cocycles.le (subset_span fun Ψ => (sat_b L.gn.2.1 (co_c Ψ i)).2 (G i Ψ).1)
omit [Fintype I] in
theorem IsFactorSections.k (D) {k} (m : k ∈ L.N) : mt (th p L.U ·) g D ∘ k = mt (th p L.U ·) g D ∧ ∀ Ψ, mt (co Ψ.1 ·) (vl Ψ ∘ g ·) D ∘ k = mt (co Ψ.1 ·) (vl Ψ ∘ g ·) D :=
  have h := fun Ψ i => (L.gn.2.2.2.2.1 k m).2.2 _ (co_c Ψ i)
  ⟨congrArg₂ (mt · · D) (funext₂ fun i y => boundedFunctionRing_ext fun Ψ => congrFun (h Ψ i).1 y) (funext₂ fun i y => boundedFunctionRing_ext fun Ψ => congrFun ((h Ψ i).2.2 _ (G i Ψ).1) y),
    fun Ψ => congrArg₂ (mt · · D) (funext fun i => (h Ψ i).1) (funext fun i => (h Ψ i).2.2 _ (G i Ψ).1)⟩
theorem IsFactorSections.ne : HoldsOffThinSet fun Ψ : Pt p (I → L.U) => ∀ T ∈ ({∅}ᶜ : Set _), ∏ i ∈ T, co Ψ i ≠ 1 := holdsOffThinSet_forall_finite (Set.toFinite _) fun T n => by
  obtain ⟨-, _, x, -, -, -, t⟩ := L.pk.2.2 I
  replace t := (t g G.z).1 {T} (by simpa using Ne.symm n) (by simp)
  obtain ⟨Ψ, e⟩ := t.gp ⊥ Ideal.isPrime_bot
  obtain ⟨j, u⟩ := t.ne (e.trans Ideal.span_singleton_zero.symm) ⟨T, by simp⟩
  exact Th_iff_exists_ne_zero_function.2 ⟨(∏ i ∈ T, th p L.U i) (x j) - 1, sub_ne_zero.2 fun e => u ((congrArg _ e).trans (map_one _)), fun Ψ v w => v (by rw [map_sub, map_one]; exact sub_eq_zero.2 (DFunLike.congr_fun ((specialize_prod_coordinate_characters Ψ T).trans w) _))⟩
set_option maxHeartbeats 1000000 in
theorem IsFactorSections.a {i} {S : Finset I} (o : {i} ∈ Finset.Icc {i} S) : HoldsOffThinSet (fun ψ => ∀ Ψ : ContinuousCharacterPoint p _, Ψ.1 = ψ → (∃ M, IsInvariantSectionGraph (mt (co Ψ.1 ·) (vl Ψ ∘ g ·) _) L.N ⟨_, o⟩ (L.Y (co Ψ.1 i)) M) → ∃ M, FractionFieldSection (mt (th p L.U ·) g _) L.N ⟨_, o⟩ (FamilySectionsAlong (th p L.U i) L.Y) M) ∧
    ∀ M, FractionFieldSection (mt (th p L.U ·) g _) L.N ⟨_, o⟩ (FamilySectionsAlong (th p L.U i) L.Y) M → ∀ Ψ : ContinuousCharacterPoint p _, Ψ.1 ∈ FiniteOrderCharacters₂ p _ → IsGoodPointOfFamily L.N L.Y (co Ψ.1 i) → (∃ d, vl Ψ d ≠ 0 ∧ ∀ c ∈ FamilySectionsAlong (th p L.U i) L.Y, ∃ b ∈ M, (b · ⟨_, o⟩) = d • c) ∧
      IsInvariantSectionGraph (mt (co Ψ.1 ·) (vl Ψ ∘ g ·) _) L.N ⟨_, o⟩ (L.Y (co Ψ.1 i)) (vm (vl Ψ) M) ∧ ∀ {e ξ} (j : IsJetAt vl Ψ e), (∀ x T J, (e (mt (th p L.U ·) g (Finset.Icc {i} S) x T J)).snd = ξ x * vl Ψ (mt (th p L.U ·) g _ x T J)) → ξ ∈ ContinuousTwistedCocycles (1 : Pt p L.U) → LimitCocycleContinuous →
      ∀ σ, (∀ y, σ y = !![co Ψ.1 i y, 0; co Ψ.1 i y * ξ y, co Ψ.1 i y]) → ∃ M ≤ MatrixCocycles₃ (dm2 (mt (co Ψ.1 ·) (vl Ψ ∘ g ·) _) ξ), (∀ b ∈ M, (∀ k ∈ L.N, b ∘ k ∈ M) ∧ ((fun y => b y ∘ ![.inl ⟨_, o⟩, .inr ⟨_, o⟩]) ∈ MatrixCoboundaries₂ σ →
        b ∈ MatrixCoboundaries₂ (dm2 (mt (co Ψ.1 ·) (vl Ψ ∘ g ·) _) ξ))) ∧ ∀ β ∈ MatrixCoboundaries₂ σ ⊔ span _ {d | ∃ k ∈ L.N, ∃ c ∈ MatrixCocycles₃ σ, d = c ∘ k - c}, ∃ b ∈ M, (fun y => b y ∘ ![.inl ⟨_, o⟩, .inr ⟨_, o⟩]) = β := by
  obtain ⟨-, _, x, zs, -, w, t⟩ := L.pk.2.2 I
  obtain ⟨t, v⟩ := t g G.z
  replace t := t (.Icc {i} S) (by simp) fun J a T b => Finset.Icc_subset_Icc (Finset.mem_Icc.1 a).1 (Finset.mem_Icc.1 b).2
  obtain ⟨_, w⟩ := w _ L.gn.1 i _ rfl
  have e : ∏ j ∈ {i}, th p L.U j = th p L.U i := Finset.prod_singleton ..
  have bw : TwistedCoboundaries (∏ j ∈ {i}, th p L.U j) ≤ FamilySectionsAlong (th p L.U i) L.Y := fun c m => mem_familySectionsAlong_iff.2 fun Ψ => (sat_b L.gn.1 (co_c Ψ i)).1 (map_comp_mem_coboundaries (vl Ψ) (θ := th p L.U i) (by rwa [e] at m))
  have sw := fun k m => And.intro (fun c u => mem_familySectionsAlong_iff.2 fun Ψ => L.yk (co_c Ψ i) m _ (mem_familySectionsAlong_iff.1 u Ψ) : ∀ c ∈ FamilySectionsAlong (th p L.U i) L.Y, c ∘ k ∈ FamilySectionsAlong (th p L.U i) L.Y) fun b u => And.intro (L.zk m (G.k (.Icc {i} S) m).1 b u) (G.k (.Icc {i} S) m).1
  simp only [← pv_value_mt]
  have z0 : (fun T : Finset.Icc {i} S => T.1.card - 1) ⟨_, o⟩ = 0 := by simp
  obtain ⟨d, d0, h⟩ := t.ge (v i S) z0 bw sw
  refine ⟨Th_iff_exists_ne_zero_function.2 ⟨d, d0, fun Ψ n Ψ' e => ?_⟩, fun M F Ψ c k => ?_⟩
  · obtain rfl : Ψ' = Ψ := Subtype.ext e
    rw [← (w Ψ').1]; exact h Ψ' n
  have r := (w Ψ).2 (holdsOffThinSubset_mono k.2.2 fun _ _ _ => And.left)
  rw [← (w Ψ).1] at r
  obtain ⟨⟨d, d0, on⟩, h⟩ := t.xb (v i S) z0 bw sw F Ψ r fun Φ f a b T n => by
    rw [specialize_prod_coordinate_characters, specialize_prod_coordinate_characters, (w Φ).1, Finset.prod_singleton]; exact L.gn.2.2.2.2.2.1 I T i ((Finset.mem_Icc.1 T.2).1 (by simp)) Φ Ψ f (fun e => n (Subtype.ext e)) a b c k
  exact ⟨⟨d, d0, on⟩, by rwa [(w Ψ).1] at h, fun j a z ba σ u => xa_pt j a z ba t z0 F r d0 on (fun s m k n => mem_familySectionsAlong_iff.2 fun Φ => by
    convert ((L.gn.2.2.2.2.1 k n).2.2 _ (co_c Φ i)).2.1 _ (vl_comp_mem_cocycles Φ (θ := th p L.U i) (zs_eq_cocycles.ge (by simpa only [e] using m))) using 1; exacts [rfl, funext fun _ => map_sub (vl Φ) _ _]) (by have := zs i Ψ k.1; rwa [← e, ← Finset.prod_singleton (co Ψ.1) i, ← specialize_prod_coordinate_characters] at this) fun y => (u y).trans (by rw [show co Ψ.1 i y = vl Ψ (th p L.U i y) from rfl, ← e])⟩
end ProPGrothendieck.VirtuallySolubleAction
