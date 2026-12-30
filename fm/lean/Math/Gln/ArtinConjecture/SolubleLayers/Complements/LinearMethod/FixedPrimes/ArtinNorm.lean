import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ArtinFormalismGroupRing
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Comparison
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fix.Grp
open Fam IsLocalRing
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {K K' : LimitField p} [B.Over K.toSubgroup]
  [B.Over K'.toSubgroup] {Λ Λ' U : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ']
  [CommGroup U] [Fintype U] {X : Forms B W K Λ} {X' : Forms B W K' Λ'} {b : Λ' →+* Λ} [IsLocalHom b]

variable [TopologicalSpace U] [DiscreteTopology U]

variable (hU : IsPGroup p U) {S T : Set (Place p)} [Fact (IsLevel K.toSubgroup S)] [Fact (IsLevel K'.toSubgroup S)]
  [Fact (IsLevel K.toSubgroup T)] [Fact (IsLevel K'.toSubgroup T)] (le : K' ≤ K)

theorem artin_lower (hV : V.IsNormalisedByLocalModel) {ν : Ch K} (bc : X.Rel X' b fun _ => Z.Form.IsBC) {I : Type} [Fintype I] {μ : I → Ch K}
    (inj : Function.Injective μ) (card : Fintype.card I = K'.toSubgroup.relIndex K) (hμ : ∀ i, Ch.res (μ i) le = 1 ∧ Z.UnrOut S (μ i))
    {Θ : I → Bool → (edge B K S).𝔸 Λ} {Θ₁} (h : ∀ i, V.IsΘ X (ν * μ i) S (Θ i)) (h₁ : V.IsΘ X' (Ch.res ν le) S Θ₁)
    {F : I → Bool → (edge B K T).𝔸 Λ} {F₁} (k : ∀ i, V.IsΘ X (ν * μ i) T (F i)) (k₁ : V.IsΘ X' (Ch.res ν le) T F₁)
    (prim : (∀ i t, (F i t).Primitive) ∨ ∀ t, (Fam.down B le (subset_refl T) b (F₁ t)).Primitive) (sub : S ⊆ T) (t) :
    ∃ u, (∏ i, F i t) * u = Fam.down B le (subset_refl T) b (F₁ t) ∧
      (∏ i, Θ i t) * Fam.down B le_rfl sub (.id Λ) u = Fam.down B le (subset_refl S) b (Θ₁ t) :=
  (hV.artin_two b sub le bc inj card hμ h h₁ k k₁ prim).2 t

attribute [local instance] ArtinSoluble.L.Fix.Grp.instIsCNLSubtypeUltraPadicComplexMemSubringWW
variable {π : K.toSubgroup →ₜ* U} (sur : Function.Surjective π) (ker : ∀ g, π g = 1 ↔ g.1 ∈ K') (rel : X.Rel X' b fun _ => Z.Form.IsBC)
include sur ker rel

theorem dense_split : Fam.Dense fun x => ∃ y : Pt p Λ, y.x = x ∧ ∃ (hY : IsLim B W K (X.π x) X.S₀ y.C) (μ : U → Ch K),
    hY.forms.Rel X' (y.f.comp b) (fun _ => Z.Form.IsBC) ∧ μ.Injective ∧ Fintype.card U = K'.toSubgroup.relIndex K ∧
    ∀ (S) [Fact (IsLevel K.toSubgroup S)] (πS : Cl K.toSubgroup S →ₜ* U), πS.comp (toCl _ S) = π → ∀ Θ, V.IsΘ X 1 S Θ →
      (∀ i, Ch.res (μ i) le = 1 ∧ Z.UnrOut S (μ i)) ∧ ∃ F : U → Bool → (edge B K S).𝔸 y.C.WW, (∀ i, V.IsΘ hY.forms (1 * μ i) S (F i)) ∧
        (∀ t, (edge B K S).spec y.f (nm hU πS (Θ t)) = ∏ i, F i t) ∧ ∀ i t, (Θ t).Primitive → (F i t).Primitive := by
  refine Fam.Dense.mono rel fun x ⟨hx, hx', bc⟩ => ?_
  obtain ⟨y, rfl, lim⟩ := X.lim x hx
  obtain ⟨C, hC, η, ξ, i1, i2, e⟩ := exists_chars U y.C
  have hY := lim.mono lim.level subset_rfl hC
  refine ⟨y.up hC, rfl, hY, fun i => ch π (ξ i), fun a h => Subtype.ext (h C.WW.subtype ⟨rfl, hx', bc⟩),
    fun i j h => i1 (MonoidHom.ext (sur.forall.2 (DFunLike.congr_fun h))), ?_, fun S _ πS eπ Θ hΘ => ?_⟩
  · rw [Subgroup.relIndex, ← show π.toMonoidHom.ker = K'.toSubgroup.subgroupOf K from Subgroup.ext ker, Subgroup.index_ker,
      MonoidHom.range_eq_top.2 sur, Subgroup.card_top, Nat.card_eq_fintype_card]
  subst eπ
  refine ⟨fun i => ⟨ContinuousMonoidHom.ext fun g => (congrArg (ξ i) ((ker ⟨g, le g.2⟩).2 g.2)).trans (map_one _), fun w hw g hg => ?_⟩,
    _, fun i => (hΘ.spec (X₁ := hY.forms) (y.up hC).f (by rintro _ rfl; exact ⟨hx, .of_forall fun m => (⟨by simp, by simp⟩ : (X.π y.x m).IsConj 1 (X.π y.x m))⟩)).twist
      ((η i).comp πS.toMonoidHom) (fun _ => sub_one_mem hU _ _) (ξ := ch πS (ξ i)) (isOfFinOrder_ch _ _) (by rintro _ rfl g; exact e _ _),
    fun t => (spec_norm hU _ _ (y.up hC).f i2 _).trans (Edge.spec_id _ _), fun i t h k => ?_⟩
  · change ξ i (πS (toCl _ S g)) = 1
    rw [← cl_coe, cl_eq_one_of_mem_I hw hg, map_one, map_one]
  · exact ((edge B K S).primitive_spec (y.up hC).f).2 h ((Submodule.sub_mem_iff_right _ k).1 (Ideal.le_radical (Edge.twist_sub_mem _ _ _ _)))

theorem artin_top (hV : V.IsNormalisedByLocalModel) {πT : Cl K.toSubgroup T →ₜ* U} (eT : πT.comp (toCl _ T) = π) {Θ Θ'} (h : V.IsΘ X 1 T Θ) (h' : V.IsΘ X' 1 T Θ')
    (prim : (∀ t, (Θ t).Primitive) ∨ ∀ t, (Fam.down B le (subset_refl T) b (Θ' t)).Primitive) (t) :
    (Fam.down B le (subset_refl T) b (Θ' t)).Primitive ∧ Associated (nm hU πT (Θ t)) (Fam.down B le (subset_refl T) b (Θ' t)) := by
  have k : Fam.Dense fun x => (∀ t, (nm hU πT (Θ t)).Primitive) ∧ ∃ y : Pt p Λ, y.x = x ∧
      Sim _ (fun t => (edge B K T).spec y.f (nm hU πT (Θ t))) fun t => (edge B K T).spec y.f (Fam.down B le (subset_refl T) b (Θ' t)) := by
    refine (dense_split (V := V) hU le sur ker rel).mono fun x ⟨y, e, hY, μ, r, inj, card, k⟩ => ?_
    obtain ⟨hμ, F, hF, eF, pF⟩ := k T πT eT Θ h
    have sp (z) : (edge B K T).spec y.f (Fam.down B le (subset_refl T) b z) = Fam.down B le (subset_refl T) (y.f.comp b) z :=
      map_map' _ _ _ (fun _ => rfl) ..
    have pr := prim.imp (fun h i t => pF i t (h t)) fun h t => sp _ ▸ ((edge B K T).primitive_spec y.f).2 (h t)
    have s := hV.artin (y.f.comp b) subset_rfl le r inj card hμ hF h' hF h' pr
    refine ⟨fun t => ((edge B K T).primitive_spec y.f).1 ?_, y, e, by simpa only [eF, sp] using s⟩
    rw [eF]
    exact fun m => pr.elim (fun h => (Ideal.IsPrime.prod_mem_iff.1 m).elim fun i hi => h i t hi.2)
      fun h => h t (Ideal.mem_of_dvd _ (s.associated t).dvd m)
  have pr : ∀ t, (nm hU πT (Θ t)).Primitive := by_contra fun n => one_ne_zero (k 1 fun _ h => (n h.1).elim)
  have := (Sim.of_dense pr (k.mono fun _ => And.right)).associated t
  exact ⟨fun m => pr t (Ideal.mem_of_dvd _ this.symm.dvd m), this⟩

theorem artin (hV : V.IsNormalisedByLocalModel) (sub : S ⊆ T) {πS : Cl K.toSubgroup S →ₜ* U} (eS : πS.comp (toCl _ S) = π) {Θ Θ' F F'} (h : V.IsΘ X 1 S Θ)
    (h' : V.IsΘ X' 1 S Θ') (k : V.IsΘ X 1 T F) (k' : V.IsΘ X' 1 T F') (prim : ∀ t, (Fam.down B le (subset_refl T) b (F' t)).Primitive) (t) :
    Associated (nm hU πS (Θ t)) (Fam.down B le (subset_refl S) b (Θ' t)) := by
  have eT : (πS.comp (Cl.map le_rfl sub)).comp (toCl _ T) = π := eS ▸ ContinuousMonoidHom.ext fun g =>
    congrArg πS (by simpa using Cl.map_cl le_rfl sub g.2)
  obtain ⟨u, hu⟩ := (artin_top hU le sur ker rel hV eT k k' (.inr prim) t).2
  refine ⟨Units.map (Fam.down B le_rfl sub (.id Λ)).toMonoidHom u, eq_of_dense <|
    (dense_split (V := V) hU le sur ker rel).mono fun x ⟨y, e, hY, μ, r, inj, card, s⟩ => ⟨y, e, ?_⟩⟩
  obtain ⟨hμ, P, hP, eP, -⟩ := s S πS eS Θ h
  obtain ⟨-, Q, hQ, eQ, -⟩ := s T _ eT F k
  have pr (t) := ((edge B K T).primitive_spec y.f).2 (prim t)
  simp only [spec_down] at pr
  obtain ⟨v, h1, h2⟩ := artin_lower le hV r inj card hμ hP h' hQ k' (.inr pr) sub t
  have hu := congrArg ((edge B K T).spec y.f) hu
  rw [map_mul, eQ, spec_down, ← h1, mul_cancel_left_mem_nonZeroDivisors
    (Edge.mem_nonZeroDivisors _ ((Edge.primitive_mul _).1 (h1 ▸ pr t)).1)] at hu
  rw [map_mul, eP, spec_down le, ← h2, ← hu]
  exact congrArg _ ((spec_down le_rfl y.f sub _).trans (map_map' (edge B K T).isHom_id _ _ (fun _ => rfl) y.f (.id _) _).symm)

end ArtinSoluble.L.Fix.Grp
