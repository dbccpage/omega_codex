import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Cuspidality.BaseChangeInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Cuspidality.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.MainStatements₂.CuspA
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Cuspidal GeneralLinearForms.Cuspidal.Mem GeneralLinearForms.MainStatements₂.Cusps GeneralLinearForms.Main.Top
open GoodField₂ (formProperties_of_good)
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

theorem roots_add (P Q : Isobaric K) : (P + Q).roots = P.roots + Q.roots := funext fun _ => Multiset.add_bind ..
theorem roots_sum {ι : Type} (s : Finset ι) (P : ι → Isobaric K) : (∑ i ∈ s, P i).roots = ∑ i ∈ s, (P i).roots :=
  map_sum (⟨⟨Isobaric.roots, rfl⟩, roots_add⟩ : Isobaric K →+ Sys K) P s
theorem sum_ae {ι : Type} [Fintype ι] {P : ι → Isobaric K} {γ : ι → Sys K} (h : ∀ i, (P i).roots =ᶠ[cofinite] γ i) : (∑ i, P i).roots =ᶠ[cofinite] ∑ i, γ i := by
  filter_upwards [eventually_all.2 h] with v h
  simp only [roots_sum, Finset.sum_apply, h]
theorem sg (π : CuspidalRep K) : Isobaric.roots {π} =ᶠ[cofinite] π.roots := (single π).eventuallyEq

variable (G : Good K)
include G
theorem wa [Footing] (P : Isobaric K) : IsWeaklyAutomorphic P.roots := ((formProperties_of_good G).sum.has P).2.1
theorem eqv [Footing] {P Q : Isobaric K} {γ δ} (h : P.roots =ᶠ[cofinite] γ) (k : Q.roots =ᶠ[cofinite] δ) : P = Q ↔ γ =ᶠ[cofinite] δ := eq_iff (formProperties_of_good G).sum h k
theorem cd [Footing] {P : Isobaric K} {γ} (h : P.roots =ᶠ[cofinite] γ) : P.card = 1 ↔ IsCuspidalSystem γ := card (formProperties_of_good G).sum h
theorem cc [Footing] (π : CuspidalRep K) : IsCuspidalSystem π.roots := cu (formProperties_of_good G).sum π
theorem exists_cuspidalRep_roots_eventuallyEq [Footing] {γ : Sys K} (h : IsCuspidalSystem γ) : ∃ π : CuspidalRep K, π.roots =ᶠ[cofinite] γ := exists_cuspidalRep_of_cuspidal (formProperties_of_good G).sum (artin G).1 h
theorem one_roots_eventuallyEq_trivial_character [Footing] : (one K).roots =ᶠ[cofinite] ch 1 := one_ae (formProperties_of_good G).lifts
theorem mem_iff [Footing] {P : Isobaric K} {π : CuspidalRep K} {γ α} (h : P.roots =ᶠ[cofinite] γ) (k : π.roots =ᶠ[cofinite] α) : π ∈ P ↔ Member α γ := by
  rw [((formProperties_of_good G).sum.cu P γ h).2]
  exact ⟨fun m => ⟨π, m, k⟩, fun ⟨π', m, e⟩ => Multiset.singleton_inj.1 ((eqv G (sg π') (sg π)).2 (e.trans k.symm)) ▸ m⟩
theorem count_eq [Footing] (π : CuspidalRep K) (P : Isobaric K) : P.count π = pr π.roots P.roots := by
  induction P using Multiset.induction_on with
  | empty => rw [pairing_comm₄]; exact (pairing_eq_zero_of_left_eventuallyEq_zero (wa_of_cuspidal (cc G π)) .rfl).symm
  | cons α P ih =>
    rw [← Multiset.singleton_add, Multiset.count_add, roots_add, pairing_add_right₅ (wa_of_cuspidal (cc G π)) (wa G _) (wa G _), ih, single, pairing_of_cuspidal_eq_ite (cc G π) (cc G α), Multiset.count_singleton]
    simp only [← eqv G (sg π) (sg α), Multiset.singleton_inj]
theorem chr [Footing] {η : CuspidalRep K} (n : η.n = 1) : η.roots =ᶠ[cofinite] ch fun v => (η.roots v).sum := (Sato.good (formProperties_of_good G).level η).mono fun v h => by
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 (h.1.1.trans n)
  simp [hz, ch]
theorem rank_one [Footing] {η : CuspidalRep K} {e} (a : η.roots =ᶠ[cofinite] ch e) : η.n = 1 := by
  have := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨v, h, h'⟩ := (a.and (Sato.good (formProperties_of_good G).level η)).exists
  exact h'.1.1.symm.trans (by rw [h]; rfl)
theorem ex_chr [Footing] {p : CuspidalRep K → Prop} {p' : (Pl K → ℂ) → Prop} (h : ∀ η e, η.roots =ᶠ[cofinite] ch e → (p η ↔ p' e)) : (∃ η, η.n = 1 ∧ p η) ↔ ∃ e, IsCuspidalSystem (ch e) ∧ p' e :=
  ⟨fun ⟨η, n, x⟩ => ⟨_, isCuspidalSystem_congr (cc G η) (chr G n), (h η _ (chr G n)).1 x⟩, fun ⟨e, c, x⟩ => have ⟨η, a⟩ := exists_cuspidalRep_roots_eventuallyEq G c; ⟨η, rank_one G a, (h η e a).2 x⟩⟩
theorem tw_ae [Footing] {P : Isobaric K} {η : CuspidalRep K} {γ e} (h : P.roots =ᶠ[cofinite] γ) (a : η.roots =ᶠ[cofinite] ch e) : (tensor P {η}).roots =ᶠ[cofinite] tw γ e :=
  (tensor_ae (formProperties_of_good G).sum (formProperties_of_good G).lifts h ((sg η).trans a)).trans (.of_forall fun v => by simp [ten, ch, tw, Multiset.bind_singleton])
theorem dual_ae [Footing] (P : Isobaric K) : (dual P).roots =ᶠ[cofinite] cj P.roots := (Cusps.good (formProperties_of_good G).sum P).mono fun v h => ((formProperties_of_good G).lifts.of_dual _ v _ h).2
theorem one_iff [Footing] {η : CuspidalRep K} {e} (a : η.roots =ᶠ[cofinite] ch e) : {η} = one K ↔ e =ᶠ[cofinite] 1 := (eqv G ((sg η).trans a) (one_roots_eventuallyEq_trivial_character G)).trans rankOneSystem_congr
theorem hl [Footing] (P : Isobaric K) : ExactTransfers.HasIsobaricInfinitesimalCharacter₂ P.roots P.exponents := ((formProperties_of_good G).sum.has P).2.2
omit G in
theorem single_exp (π : CuspidalRep K) : Isobaric.exponents {π} = π.exponents := funext fun _ => Multiset.singleton_bind _ _

theorem powers [Footing] (π : CuspidalRep K) : Cusps2.Powers π := by
  obtain ⟨T⟩ := GoodField₂.s_stage
  have k := formProperties_of_good G
  have p : Powers π.n π.roots := (GoodField₂.s_powers T K G (mem G)).2 π.form _ ((Sato.good k.level π).mono fun _ h => h.1)
  have hl : ExactTransfers.HasIsobaricInfinitesimalCharacter₂ π.roots π.exponents := single π ▸ single_exp π ▸ hl G {π}
  have sy j := cd G (sym_ae k.sum k.lifts j π)
  have al j := cd G (alt_ae k.sum k.lifts j π)
  have st := selfTw k.sum (artin G).1 k.level k.lifts (sg π)
  have du (η : CuspidalRep K) (e) (a : η.roots =ᶠ[cofinite] ch e) : tensor (dual {π}) {η} = {π} ↔ tw (cj π.roots) e =ᶠ[cofinite] π.roots :=
    eqv G (tw_ae G (single π ▸ dual_ae G {π}) a) (sg π)
  have de (η : CuspidalRep K) (e) (a : η.roots =ᶠ[cofinite] ch e) (j) : Cusps2.DetIs π η j ↔ DetIs π.roots e j := eventually_congr (a.mono fun v h => by simp [h, ch])
  refine ⟨fun i j h => ?_, fun h => ?_, fun n a j h => ?_, fun η j n d a b => ?_, fun h => ?_⟩
  · rw [al, al, p.altDual i j h]
  · simpa only [Ne, sy, al] using p.twist (st.1 h)
  · exact (al j).2 ((p.every _ hl n ((adjointCuspidal_iff_roots k.sum (artin G).1 k.lifts π).1 a)).1 j h)
  · rw [al, al, de η _ (chr G d.1), p.selfDual _ _ j hl n ⟨isCuspidalSystem_congr (cc G η) (chr G d.1), (du η _ (chr G d.1)).1 d.2⟩ a b]
  · rw [al, st, p.four h]
    simp only [Cusps2.DualBy, DualBy, and_assoc]
    rw [ex_chr G fun η e a => and_congr (du η e a) (de η e a 2)]

theorem meanSquare [Footing] (P : Isobaric K) : P.card = 1 ↔ Tendsto (DirichletMeans.mean ∅ fun v => (P.roots v).sum * conj (P.roots v).sum) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  rw [cd G .rfl, ((mem G).cu _).1, and_iff_right (wa G P), Pair, Nat.cast_one]
  rfl

variable (GE : Good E)
include GE
theorem along_ae [Footing] (x : K →+* E) {P : Isobaric K} {γ} (h : P.roots =ᶠ[cofinite] γ) : (along x P).roots =ᶠ[cofinite] Cuspidal.along x γ :=
  letI := x.toAlgebra
  ((formProperties_of_good GE).sum.ex _ ((recipAt G GE).2.2 _ 0 (wa G P) cuspidalSum_zero).1).trans (res_congr h)
variable [Algebra K E]
theorem wr [Footing] {γ : Sys K} (h : IsWeaklyAutomorphic γ) : IsWeaklyAutomorphic (res E γ) := ((recipAt G GE).2.2 _ 0 h cuspidalSum_zero).1
theorem wi [Footing] {γ : Sys E} (h : IsWeaklyAutomorphic γ) : IsWeaklyAutomorphic (automorphicInduction K E γ) := ((recipAt G GE).2.2 0 _ cuspidalSum_zero h).2.1
theorem roots_baseChange_eventuallyEq [Footing] {P : Isobaric K} {γ} (h : P.roots =ᶠ[cofinite] γ) : (baseChange E P).roots =ᶠ[cofinite] res E γ := ((formProperties_of_good GE).sum.ex _ (wr G GE (wa G P))).trans (res_congr h)
theorem ind_ae [Footing] {P : Isobaric E} {γ} (h : P.roots =ᶠ[cofinite] γ) : (induce K P).roots =ᶠ[cofinite] automorphicInduction K E γ := ((formProperties_of_good G).sum.ex _ (wi G GE (wa GE P))).trans (automorphicInduction_congr h)
theorem norms [Footing] {η : CuspidalRep K} {e} (a : η.roots =ᶠ[cofinite] ch e) : baseChange E {η} = one E ↔ res E (ch e) =ᶠ[cofinite] ch 1 := eqv GE (roots_baseChange_eventuallyEq G GE ((sg η).trans a)) (one_roots_eventuallyEq_trivial_character GE)
omit G in
theorem conj_ae [Footing] [IsGalois K E] (σ : Gal(E/K)) {P : Isobaric E} {γ} (h : P.roots =ᶠ[cofinite] γ) : (Cusps2.conjugate σ P).roots =ᶠ[cofinite] moved σ γ := by
  refine (along_ae GE GE _ h).trans (.of_forall fun w => ?_)
  obtain ⟨_, h⟩ := Proofs₂.ExactTransfers_addG.exists_galois_placeUnder_eq s_PlacesAndEmbeddings_placesAlongEmbeddingTower s_PlacesAndEmbeddings_placesFromEmbeddingsSurjective separating_hecke_characters_galois_statement numberFieldPlaces_aux_holds (σ : E →ₐ[K] E)
  change (γ (Twisted.below (σ : E →+* E) w)).map (· ^ RecurrencesAndSeparation.gF (σ : E →ₐ[K] E) w) = _
  simp [(h w).2, moved]

theorem anyExtension [Footing] (rk : ∀ P : Isobaric E, (induce K P).rank = P.rank * Module.finrank K E) : Cusps2.AnyExtension K E := by
  have ad (P Q : Isobaric E) : induce K (P + Q) = induce K P + induce K Q := by
    rw [eqv G (ind_ae G GE .rfl) .rfl, roots_add, roots_add, compatible_with_add]
    exact ((ind_ae G GE .rfl).add (ind_ae G GE .rfl)).symm
  refine ⟨⟨fun P Q => ?_, ad⟩, ⟨fun P h => (cd G .rfl).2 (((recipAt G GE).1 _ (wa G P)).1 ((cd GE (roots_baseChange_eventuallyEq G GE .rfl)).1 h)).1, fun P => ?_⟩, fun π δ => ?_⟩
  · rw [eqv GE (roots_baseChange_eventuallyEq G GE .rfl) .rfl, roots_add, roots_add, res_add]
    exact ((roots_baseChange_eventuallyEq G GE .rfl).add (roots_baseChange_eventuallyEq G GE .rfl)).symm
  · have z (F : Type) [Field F] [NumberField F] (P : Isobaric F) : P.rank = 0 ↔ P.card = 0 := by
      induction P using Multiset.induction_on with
      | empty => simp [Isobaric.rank]
      | cons α P _ => simp [Isobaric.rank, α.pos.ne']
    have y (P : Isobaric E) : (induce K P).card = 0 ↔ P.card = 0 := by rw [← z, ← z, rk]; simp [Module.finrank_pos.ne']
    induction P using Multiset.induction_on with
    | empty => intro h; have := (y 0).2 rfl; omega
    | cons α P _ =>
      rw [← Multiset.singleton_add, ad, Multiset.card_add, Multiset.card_add]
      have a := y {α}
      have b := y P
      rw [Multiset.card_singleton] at a ⊢
      omega
  · have a := wa_of_cuspidal (cc G π)
    have b := wa_of_cuspidal (cc GE δ)
    rw [count_eq G, count_eq GE, pairing_congr₂ a (wa G _) .rfl (ind_ae G GE (sg δ)), pairing_congr₂ b (wa GE _) .rfl (roots_baseChange_eventuallyEq G GE (sg π)), pairing_comm₄, pairing_ai_eq_pairing_res b (wr G GE a)]

theorem galois [Footing] [IsGalois K E] : Cusps2.GaloisExtension K E ∧
    ((∀ σ τ : Gal(E/K), σ * τ = τ * σ) → Cusps2.AbelianExtension K E) ∧ ((Module.finrank K E).Prime → Cusps2.CyclicExtension K E) := by
  have r := recipAt G GE
  have fx (σ : Gal(E/K)) (δ : CuspidalRep E) := eqv GE (conj_ae GE σ (sg δ)) (sg δ)
  refine ⟨⟨fun P => (eqv GE (roots_baseChange_eventuallyEq G GE (ind_ae G GE .rfl)) (sum_ae fun σ => conj_ae GE σ .rfl)).2 (baseChange_automorphicInduction _), fun δ => ?_⟩, fun c => ?_, fun p => ?_⟩
  · simp only [cd G (ind_ae G GE (sg δ)), (r.2.1 ‹_› _ (wa_of_cuspidal (cc GE δ))).2, fx, cc GE δ, true_and]
  · obtain ⟨a, b⟩ := (Abel.main G (mem G) r c).1
    refine ⟨fun α => ?_, fun π => ?_, fun π π' => ?_⟩
    · rw [mem_iff G (ind_ae G GE (one_roots_eventuallyEq_trivial_character GE)) .rfl, b]
      exact ⟨fun ⟨e, o, k⟩ => ⟨rank_one G k, (norms G GE k).2 o.2⟩, fun ⟨n, k⟩ => ⟨_, ⟨isCuspidalSystem_congr (cc G α) (chr G n), (norms G GE (chr G n)).1 k⟩, chr G n⟩⟩
    · rw [cd GE (roots_baseChange_eventuallyEq G GE (sg π)), (a _ (cc G π)).1]
      simp only [Cusps2.OnNorms, and_assoc]
      rw [ex_chr G fun η e a => and_congr (norms G GE a) (and_congr (one_iff G a).not (eqv G (tw_ae G (sg π) a) (sg π)))]
      exact not_congr (exists_congr fun e => ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩)
    · rw [eqv GE (roots_baseChange_eventuallyEq G GE (sg π)) (roots_baseChange_eventuallyEq G GE (sg π')), (a _ (cc G π)).2 _ (cc G π')]
      simp only [Cusps2.OnNorms, OnNorms, and_assoc]
      rw [ex_chr G fun η e a => and_congr (norms G GE a) (eqv G (tw_ae G (sg π) a) (sg π'))]
  · have := Fact.mk p
    have := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank K E)
    obtain ⟨a, b⟩ := Abel.cyclic r p ((Abel.main G (mem G) r IsCyclic.commGroup.mul_comm).2 p)
    refine ⟨fun π => ?_, fun δ => ?_⟩
    · rw [Ne, cd GE (roots_baseChange_eventuallyEq G GE (sg π)), a _ (cc G π)]
      exact ⟨fun ⟨_, c, e⟩ => (exists_cuspidalRep_roots_eventuallyEq GE c).imp fun δ k => (eqv G (ind_ae G GE ((sg δ).trans k)) (sg π)).2 e, fun ⟨δ, e⟩ => ⟨_, cc GE δ, (eqv G (ind_ae G GE (sg δ)) (sg π)).1 e⟩⟩
    · simp only [fx, b _ (cc GE δ)]
      exact ⟨fun ⟨_, c, e⟩ => (exists_cuspidalRep_roots_eventuallyEq G c).imp fun π k => (eqv GE (roots_baseChange_eventuallyEq G GE ((sg π).trans k)) (sg δ)).2 e, fun ⟨π, e⟩ => ⟨_, cc G π, (eqv GE (roots_baseChange_eventuallyEq G GE (sg π)) (sg δ)).1 e⟩⟩

theorem inGalois [Footing] (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (ne : Nonempty (E →ₐ[K] N)) : Cusps2.InGalois K E N Good := by
  have r := recipAt G GE
  have k := formProperties_of_good G
  refine ⟨fun GN P => (eqv GN (roots_baseChange_eventuallyEq G GN (ind_ae G GE .rfl)) (sum_ae fun x : E →ₐ[K] N => along_ae GE GN x.toRingHom .rfl)).2 ?_, fun GF δ => ?_, fun p cl => ⟨fun d => ?_, fun M _ hM GM GN π => ?_⟩⟩
  · exact (s_ExactTransfers_St_mk K E N ne).mono fun w h => (h _).trans (Finset.sum_apply ..).symm
  · rw [cd G (ind_ae G GE (sg δ)), MackeyInduction.mackey G GE GF ne _ (wa_of_cuspidal (cc GE δ)), and_iff_right (cc GE δ)]
    refine forall₅_congr fun F x y _ g => ?_
    simp only [both (formProperties_of_good (GF F x y g)).sum (along_ae GE (GF F x y g) _ (sg δ)) (along_ae GE (GF F x y g) _ (sg δ))]
    exact ⟨fun h α m m' => h ⟨_, α, m, m', .rfl⟩, fun h ⟨_, α, m, m', _⟩ => h α m m'⟩
  · obtain ⟨a, c, e, h⟩ := PrimeDeg.doubly E N r count G p cl s_char d
    obtain ⟨α, x⟩ := exists_cuspidalRep_roots_eventuallyEq G c
    refine ⟨α, (eqv G (ind_ae G GE (one_roots_eventuallyEq_trivial_character GE)) (roots_add (one K) {α} ▸ (one_roots_eventuallyEq_trivial_character G).add ((sg α).trans x))).2 e, fun π => ?_⟩
    rw [cd GE (roots_baseChange_eventuallyEq G GE (sg π)), mem_iff G (endo_ae k.sum k.lifts π) x]
    exact h π.form _ ((Sato.good k.level π).mono fun _ h => h.1)
  · rw [cd GE (roots_baseChange_eventuallyEq G GE (sg π)), PrimeDeg.soluble E N r count G p cl s_burnside M GM GN hM (cc G π)]
    have b := roots_baseChange_eventuallyEq G GM (sg π)
    refine ⟨fun h δ δ' η o t m m' => ?_, fun h a e o m m' => ?_⟩
    · have c := chr GM o.1
      exact (one_iff GM c).2 (h _ _ ⟨isCuspidalSystem_congr (cc GM η) c, (norms GM GN c).1 o.2⟩ ((mem_iff GM b .rfl).1 m)
        ((mem_iff GM b ((eqv GM (tw_ae GM (sg δ) c) (sg δ')).1 t).symm).1 m'))
    · obtain ⟨δ, x⟩ := exists_cuspidalRep_roots_eventuallyEq GM m.1
      obtain ⟨δ', x'⟩ := exists_cuspidalRep_roots_eventuallyEq GM m'.1
      obtain ⟨η, c⟩ := exists_cuspidalRep_roots_eventuallyEq GM o.1
      exact (one_iff GM c).1 (h δ δ' η ⟨rank_one GM c, (norms GM GN c).2 o.2⟩ ((eqv GM (tw_ae GM ((sg δ).trans x) c) ((sg δ').trans x')).2 .rfl)
        ((mem_iff GM b x).2 m) ((mem_iff GM b x').2 m'))
end GeneralLinearForms.MainStatements₂.CuspA
