import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.TaylorSeries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.BoundaryRings
noncomputable section
namespace ArtinSoluble.L.KuriharaNumbers
open Function
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L' : LimitField p} [B.Over L.toSubgroup] [B.Over L'.toSubgroup]
  {Λ R R' ι κ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing R] [CommRing R']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  {θ : Sys B L Λ} {T : KuriharaLevel L} {Q : ι → Marked p} {x : BoundaryTwist B L Λ R}


namespace BoundaryExpansions
open Expansion Iwasawa
set_option linter.unusedSectionVars false
variable {S U : KuriharaLevel L} {Z Z' : Set (Place p)} {D D' : Finset ι → R}

theorem lower_lower (h : S ≤ T) (k : T ≤ U) (r : Rg B Λ U) : lower h (lower k r) = lower (h.trans k) r :=
  Lead.Groups.lower_lower (𝒢 := Lead.full L) (S := ⟨_, S.level⟩) (T := ⟨_, T.level⟩) (U := ⟨_, U.level⟩) h k r
theorem lower_self (h : S ≤ S) (r : Rg B Λ S) : lower h r = r := Lead.Groups.lower_self (𝒢 := Lead.full L) (S := ⟨_, S.level⟩) h r
theorem sub (h : S ≤ T) : S.S ⊆ T.S := h
theorem lower_alg (h : S ≤ T) (r) : lower h (algebraMap _ (Rg B Λ T) r) = algebraMap _ _ (System.lower L.toSubgroup Λ (sub h) r) :=
  (Edge.map_algebraMap ..).trans (by simp)
theorem iw_raise_eq_comp_lower (h : x.T ≤ T) : (x.raise h).iwasawaTwist = x.iwasawaTwist.comp (System.lower L.toSubgroup Λ (sub h)).toRingHom :=
  RingHom.ext fun r => congrArg x.f (lower_alg h r)
theorem cof_raise (h : x.T ≤ T) (q) : θ.cof (x.raise h) q = θ.cof x q := by simp [Sys.cof, iw_raise_eq_comp_lower]
theorem ps (T S : KuriharaLevel L) : IsPrimeSet L.toSubgroup (T.S \ S.S) := T.level.1.diff S.level.stable
theorem eul_raise (h : x.T ≤ T) (k : IsPrimeSet L.toSubgroup Z) : θ.eul (x.raise h) Z = θ.eul x Z := by
  rw [Sys.eul, iw_raise_eq_comp_lower]; exact congrArg x.iwasawaTwist (θ.base.lower_eul _ k)
theorem eul_tower (h : S ≤ T) (k : T ≤ U) : θ.eul x (U.S \ S.S) = θ.eul x (U.S \ T.S) * θ.eul x (T.S \ S.S) := by
  simp only [Sys.eul, θ.base.eul_tower S.level T.level U.level h k, map_mul]

theorem lower_meas (n : θ.NormRel x.T.S) (h : x.T ≤ T) (k : T ≤ U) : ∃ a, lower k (θ.meas U) = a * θ.meas T ∧ (x.raise h).f a = θ.eul x (U.S \ T.S) :=
  ⟨θ.eul ⟨T, .id _⟩ _, (n.mono h).val_raise (x := ⟨T, .id _⟩) k, eul_raise h (ps U T)⟩

def add (T : KuriharaLevel L) (Q : ι → Marked p) : KuriharaLevel L := ⟨_, T.level.union (System.isPrimeSet_iUnion fun i => (Q i).w)⟩
theorem add_S (T : KuriharaLevel L) (Q : ι → Marked p) : T.S ∪ ⋃ i, (Q i).w.prime L = (add T Q).S := rfl
theorem le_add : T ≤ add T Q := Set.subset_union_left
theorem mem_add (i) : (Q i).w ∈ (add T Q).S := System.mem_add i
theorem add_le (h : S ≤ T) (m : ∀ i, (Q i).w ∈ T.S) : add S Q ≤ T :=
  Set.union_subset h (Set.iUnion_subset fun i => System.prime_subset T.level.stable (m i))
theorem disj (n : ∀ i, (Q i).w ∉ T.S) : Disjoint T.S (⋃ i, (Q i).w.prime L) :=
  Set.disjoint_iUnion_right.2 fun i => System.disjoint_prime T.level.stable (n i)
theorem add_diff (n : ∀ i, (Q i).w ∉ T.S) : (add T Q).S \ (add S Q).S = T.S \ S.S :=
  Set.ext fun w => by have := (disj n).notMem_of_mem_left (a := w); simp only [← add_S, Set.mem_diff, Set.mem_union]; tauto
theorem eul_add (h : S ≤ T) (k : add T Q ≤ U) (n : ∀ i, (Q i).w ∉ T.S) :
    θ.eul x (U.S \ (add S Q).S) = θ.eul x (U.S \ (add T Q).S) * θ.eul x (T.S \ S.S) := by
  rw [eul_tower (add_le (h.trans le_add) mem_add) k, add_diff n]

theorem tame_comp (t : IsTame T Q) (e : κ ↪ ι) : IsTame T (Q ∘ e) := by
  obtain ⟨F, a, b⟩ := t
  refine ⟨(Aux.mulHom (LinearMap.funLeft ℤ ℤ_[p] (Sum.map e e)).toAddMonoidHom (continuous_pi fun _ => continuous_apply _)).comp F,
    fun w hw g m l => by simp [a w hw g m l], fun i => ⟨funext fun k => (congrFun (b (e i)).1 (k.map e e)).trans ?_,
    funext fun k => (congrFun (b (e i)).2 (k.map e e)).trans ?_⟩⟩ <;>
  · change (Pi.single _ 1 : ι ⊕ ι → ℤ_[p]) _ = (Pi.single _ 1 : κ ⊕ κ → ℤ_[p]) _
    cases k <;> simp [Pi.single_apply]

variable (θ Q) in
abbrev HasExpansionAt (h : x.T ≤ T) (r : Rg B Λ T) (D : Finset ι → R) : Prop :=
  HasExpansion (x.raise h).f r (fun i => algebraMap _ _ (Iwasawa.of Λ (cl L T.S (Q i).τ) - 1))
    (fun i => algebraMap _ _ (θ.base.euler T.S (Q i).w (Q i).φ)) D

theorem ex_lower (h : x.T ≤ T) (k : T ≤ U) {r} (e : HasExpansionAt θ Q (h.trans k) r D) : HasExpansionAt θ Q h (lower k r) D := by
  have := e.push (lower k) (x.raise h).f fun r => congrArg x.f (lower_lower h k r)
  simp only [lower_alg, map_sub (System.lower _ _ _), map_one, System.lower_of, System.lower_euler] at this
  exact this

variable (t : θ.Through x Q)
include t

theorem exists_onto (le : x.T ≤ T) : ∃ A, IsPrimeSet L.toSubgroup A ∧ Aux.Onto L.toSubgroup ℤ_[p] T.S A ∧
    (∀ Z ⊆ A, IsUnit (θ.eul x Z)) ∧ ∀ w ∈ A, w.IsDeep L ∧ w ∉ T.S := by
  obtain ⟨U, hU, rich⟩ := t.base.rich
  obtain ⟨A, aux, deep, onto⟩ := Aux.exists_onto t.base.odd t.base.complex (T.level.union hU.1) rich
  have n {w} (m : w ∈ A) := not_or.1 (aux.disjoint.notMem_of_mem_right m)
  refine ⟨A, aux.primeSet, onto.anti T.level.stable Set.subset_union_left, fun Z s => θ.base.isUnit_eul _ fun w m φ hφ => ?_, fun w m => ⟨deep w m, (n m).1⟩⟩
  obtain ⟨q, m, pr, ov, one, ⟨a, ha, -, r⟩, -⟩ := aux.frob w (s m)
  rw [t.base.normRel.euler_eq (fun k => (n m).1 (le k)) ov.isFrob pr hφ]
  exact ha q ⟨ov, deep _ m⟩ one (n m).2 (ramKer_mono le_rfl Set.subset_union_right r)

theorem exists_tame (le : x.T ≤ T) (mem : ∀ i, (Q i).w ∈ T.S) (V : KuriharaLevel L) :
    ∃ U, T ≤ U ∧ IsTame U Q ∧ (∀ Z ⊆ U.S \ T.S, IsUnit (θ.eul x Z)) ∧ ∀ w ∈ U.S \ T.S, w.IsDeep L ∧ w ∉ V.S := by
  obtain ⟨A, hA, onto, u, d⟩ := exists_onto t (le_sup_of_le_left le (b := V))
  have s : (T.S ∪ A) \ T.S ⊆ A := fun _ m => m.1.resolve_left m.2
  refine ⟨⟨_, T.level.union hA⟩, Set.subset_union_left, ?_, fun Z k => u Z (k.trans s), fun w m => (d w (s m)).imp_right (mt .inr)⟩
  choose c c1 c2 _ using fun i => (t.base.deep i).exists_coords
  let δ (a k : ι ⊕ ι) : ℤ_[p] := (Pi.single a 1 : ι ⊕ ι → ℤ_[p]) k
  have lin (a b : ℤ_[p]) : ∃ f : Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative ℤ_[p], ∀ z, f (.ofAdd z) = .ofAdd (a * z.1 + b * z.2) :=
    ⟨Aux.mulHom (.coprod (.mulLeft a) (.mulLeft b)) (by fun_prop : Continuous fun z : _ × _ => a * z.1 + b * z.2), fun _ => rfl⟩
  choose l hl using lin
  choose f f1 f2 f3 using fun k => onto.exists_char (fun i => (Q i).w) (fun i => .inl (mem i)) t.base.inj fun i => (l (δ (.inl i) k) (δ (.inr i) k)).comp (c i)
  choose F hF using fun k => Aux.exists_cl (S := T.S ∪ A) (f k) fun w n => f3 k w (mt .inr n) fun i m => n (.inl (System.prime_subset T.level.stable (mem i) m))
  obtain ⟨E, hE⟩ := Aux.exists_pi F
  refine ⟨E, fun w hw g m l => hE _ 0 fun k => (hF k g l).trans (f2 k w ((T ⊔ V).level.2 hw) (fun i => ?_) _ m), fun i => ⟨hE _ _ fun k => ?_, hE _ _ fun k => ?_⟩⟩
  · exact (System.disjoint_prime x.T.level.stable (t.base.notMem i)).notMem_of_mem_left (x.T.level.2 hw)
  · have m := (t.base.deep i).isTau.1
    rw [hF k _ m.2, f1 k i _ (Place.I_le_D _ m.1), ContinuousMonoidHom.comp_toFun, c1 i _ rfl, hl]; simp [δ]
  · have m := (t.base.deep i).isFrob
    rw [hF k _ m.1, f1 k i _ m.mem_D, ContinuousMonoidHom.comp_toFun, c2 i _ rfl, hl]; simp [δ]

theorem cof_unit (J : Finset ι) : IsUnit (∏ i ∈ J, θ.cof x (Q i)) := IsUnit.prod_iff.2 fun i _ => t.base.simple i

theorem lead {F a b} (k : x.IsArc F Q a b) {r c} (e : HasExpansionAt θ Q k.le r fun J => c * ((∏ i ∈ J, θ.cof x (Q i)) * D J)) :
    Expansion.Lead (Fintype.card ι) (F.f r) (c * (∏ i, θ.cof x (Q i)) * form D a b) := by
  refine (congrArg _ ?_).mp (e.lead F.f k.const (y := fun i => b i * θ.cof x (Q i)) (fun i => k.arc.lead_tau (t.base.deep i) (t.base.notMem i))
    fun i => k.arc.lead_euler (t.base.root i))
  rw [form, form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.prod_mul_prod_compl J, Expansion.mono, Expansion.mono, Finset.prod_mul_distrib]; ring

theorem ex_unique {le : x.T ≤ T} (mem : ∀ i, (Q i).w ∈ T.S) (tame : IsTame T Q) {r} (e : HasExpansionAt θ Q le r D) (e' : HasExpansionAt θ Q le r D') : D = D' := by
  refine form_injective fun a b => ?_
  choose c hc using fun i => exists_eq_mul_left_of_dvd ((t.base.simple i).dvd (a := b i))
  obtain ⟨f, k⟩ := tame.exists_arc le mem a c
  have {D} (e : HasExpansionAt θ Q le r D) := e.lead f k.const (fun i => k.arc.lead_tau (t.base.deep i) (t.base.notMem i)) fun i => k.arc.lead_euler (t.base.root i)
  rw [funext hc]; exact (this e).unique (this e')

theorem exists_isKur : ∃ D, θ.IsKurihara₂ x Q D := by
  have ex {T} (k : x.T ≤ T) (m : ∀ i, (Q i).w ∈ T.S) (tame : IsTame T Q) : ∃ D, HasExpansionAt θ Q k (θ.meas T) D := by
    obtain ⟨c, hc⟩ := t.norm.exists_form k t.base.deep (fun i => ⟨m i, t.base.notMem i⟩) t.base.inj tame
    exact ⟨_, .of_eq _ hc⟩
  obtain ⟨U, k1, tame, u, -⟩ := exists_tame t (le_add (Q := Q)) mem_add x.T
  have s1 := le_add.trans k1
  have m1 (i) : (Q i).w ∈ U.S := k1 (mem_add i)
  obtain ⟨D₁, e1⟩ := ex s1 m1 tame
  choose D hD using fun J => ((u _ subset_rfl).mul (cof_unit t J)).dvd (a := D₁ J)
  refine ⟨D, fun T k m => ?_⟩
  have l : T ≤ T ⊔ U := le_sup_left
  have r : U ≤ T ⊔ U := le_sup_right
  obtain ⟨D₂, e2⟩ := ex (k.trans l) (fun i => l (m i)) (tame.mono r)
  obtain ⟨α, a1, a2⟩ := lower_meas t.norm s1 r
  obtain ⟨β, b1, b2⟩ := lower_meas t.norm k l
  have a := ex_lower s1 r e2
  have b := ex_lower k l e2
  rw [a1] at a
  rw [b1, ex_unique t m1 tame a (e1.mul_left _)] at b
  refine .of_mul_left (a := β) ?_ ((congrArg (HasExpansionAt θ Q k _) (funext fun J => ?_)).mp b)
  · rw [b2]; exact u _ fun w hw => ⟨hw.1.resolve_left hw.2, fun x => hw.2 (add_le k m x)⟩
  · rw [hD, a2, b2, add_S]; simp only [← mul_assoc, ← eul_tower k1 r, ← eul_tower (add_le k m) l]

theorem exists_unram (b : ι → R) : ∃ (F : BoundaryTwist B L Λ (PowerSeries R)) (le : x.T ≤ F.T), IsUnit (θ.eul x (F.T.S \ x.T.S)) ∧ (∀ i, (Q i).w ∉ F.T.S) ∧
    (∀ r, (F.f r).constantCoeff = x.f (lower le r)) ∧ (∀ a, F.coef a = .C (x.coef a)) ∧ ∀ i, F.ch (Q i).φ = .C (x.ch (Q i).φ) * (1 + .C (b i) * .X) := by
  obtain ⟨A, hA, onto, u, d⟩ := exists_onto t (le_add (Q := Q))
  obtain ⟨T, hT⟩ : ∃ T : KuriharaLevel L, T.S = x.T.S ∪ A := ⟨⟨_, x.T.level.union hA⟩, rfl⟩
  have le : x.T ≤ T := Set.subset_union_left.trans hT.ge
  obtain ⟨G, hG⟩ := onto.frob_basis _ _ (fun i => (t.base.deep i).isFrob) mem_add t.base.inj (Set.subset_union_right.trans hT.ge)
  have free : IsFreeFamily p fun i => cl L.toSubgroup T.S (Q i).φ := .of_hom G hG
  obtain ⟨f, f1, f2, f3⟩ := Lead.exists_deformation free (x.raise le).f (fun i => (PowerSeries.C (b i) * .X : PowerSeries R))
    fun i => (by simp : PowerSeries.constantCoeff (PowerSeries.C (b i) * .X) = 0)
  refine ⟨⟨T, f⟩, le, u _ fun _ m => (hT.le m.1).resolve_left m.2, fun i m => (hT.le m).elim (t.base.notMem i) fun m => (d _ m).2 (mem_add i), f1, fun a => ?_, fun i => ?_⟩
  · rw [show x.coef a = (x.raise le).coef a by simp [BoundaryTwist.coef, iw_raise_eq_comp_lower]]
    simp only [BoundaryTwist.coef, BoundaryTwist.iwasawaTwist, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]; exact f2 a
  · rw [show x.ch (Q i).φ = (x.raise le).ch (Q i).φ by simp [BoundaryTwist.ch, iw_raise_eq_comp_lower]]; exact f3 i

omit t in
theorem form_sum (c : Finset (ι ⊕ κ) → R) (X Y) : form c X Y =
    form (fun J => form (fun J' => c (J.disjSum J')) (fun i => X (.inr i)) fun i => Y (.inr i)) (fun i => X (.inl i)) fun i => Y (.inl i) := by
  simp only [form, Finset.sum_mul]
  rw [← Finset.sumEquiv.symm.toEquiv.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => by simp [mono_eq_prod]; ring

end ArtinSoluble.L.KuriharaNumbers.BoundaryExpansions
