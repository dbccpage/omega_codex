import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMapLemmas.IndependentSequenceInduction
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.ChangeOfCoefficients
namespace ArtinAllFields.EF.RankInduction₂.Ex
open CategoryTheory IsLocalRing ArtinAllFields.CyclicPatchedModules GoodMapLemmas
open ArtinAllFields.CyclicPatchedModules.CommonCurve (IsRes)
variable {B B' : Type} [CommRing B] [IsLocalRing B] [CommRing B'] {P P' P'' : CyclicPatchedModules.Cx B} {I I' I'' : Ideal B} {j : ℤ} {c c' : ℕ}
  {g : Mat P P'} {g' : Mat P' P''}

theorem apart_of_derivations {K : Type} [Field K] [Algebra B K] [IsLocalHom (algebraMap B K)] (ne : I ≠ ⊤) (D : Fin c → Derivation ℤ B K)
    (kill : ∀ k, ∀ x ∈ I', D k x = 0) (ind : ∀ a : Fin c → K, (∀ x ∈ I, ∑ k, a k * D k x = 0) → a = 0) : Apart I I' c :=
  derivations ne D kill ind

theorem Good.hit (R' : IsRes P' j I') (h : Good j c g) (ch : IsChainMapMod ⊥ c g) {i : ℤ} (e : i + c = j) : I' ≤ maximalIdeal B ∧
    ∃ (ε : P'.X j →ₗ[B] B) (v : _), IsAug I' ε v ∧ NonzeroOnFibreCohomology (ε ∘ₗ g i j) ∧ GoodMapLemmas.IsCocycleModIdeal I' (ε ∘ₗ g i j) := by
  obtain ⟨k, _, y, hy, un⟩ := h
  obtain rfl : k = i := by omega
  obtain ⟨ε, v, A⟩ := exists_aug R'
  have l := le_max R' un
  exact ⟨l, ε, v, A, ⟨y, hy, mt (A.mem l).2 un⟩, fun z hz => A.co _ (ch.map_mem_bdy_of_isCh hz j)⟩

theorem Good.id (R : IsRes P j I) (ne : I ≠ ⊤) : Good j 0 (mat (𝟙 P)) := by
  obtain ⟨ε, v, A⟩ := exists_aug R
  have l := le_maximalIdeal ne
  exact ⟨j, by simp, v, cyc_mono bot_le (R.mem_cyc v), fun h => by simpa using add_mem (l A.one) ((A.mem l).1 h)⟩

theorem GoodMapLemmas.null_sub {Q Q' : CyclicPatchedModules.Cx B'} {g : Mat Q Q'} (ch : IsChainMapMod ⊥ c g) {Φ : Q ⟶ Q} {Φ' : Q' ⟶ Q'} {φ φ' : B'} (v : Null ⊥ 0 (mat Φ - φ • mat (𝟙 Q)))
    (v' : Null ⊥ 0 (mat Φ' - φ' • mat (𝟙 Q'))) (eq : CyclicPatchedModules.Inter ⊥ c g Φ Φ') : Null ⊥ c ((φ - φ') • g) := null_iff.2 fun i l e => by
  convert add_mem (sub_mem (eq.entry i l) (ch.post_nulls (v.entry i i) l)) (ch.pre_nulls (v'.entry l l) i) using 1
  ext; simp [sub_smul]

omit [IsLocalRing B] in
theorem GoodMapLemmas.null_hasVal (R : IsRes P j I) {Φ : P ⟶ P} {φ : B} (v : HasVal ⊥ j Φ φ) : Null ⊥ 0 (mat Φ - φ • mat (𝟙 P)) := null_iff.2 fun i l e => by
  obtain rfl : i = l := by omega
  simpa using null_val R v i

section
variable (R : IsRes P j I) (R' : IsRes P' j I')
include R R'

theorem Good.not_apart (h : Good j c g) (ch : IsChainMapMod ⊥ c g) : ¬ Apart I I' (c + 1) := fun ⟨x, m, ind⟩ => by
  obtain ⟨-, _, _, -, hit, co⟩ := h.hit R' ch (sub_add_cancel j c)
  have := (hit.descend R co m ind).1
  omega

theorem Good.le (h : Good j c g) (ch : IsChainMapMod ⊥ c g) {x : Fin c → B} (mem : ∀ i, x i ∈ I) (ind : Indep I' x) : I ≤ I' ⊔ .span (Set.range x) :=
  let ⟨_, _, _, _, hit, co⟩ := h.hit R' ch (sub_add_cancel j c)
  (hit.descend R co mem ind).2 (sub_add_cancel j c)

theorem Good.le_max (h : Good j c g) (ch : IsChainMapMod ⊥ c g) : I ≤ maximalIdeal B := le_maximalIdeal fun top => by
  obtain ⟨i, e, y, hy, un⟩ := h
  obtain ⟨k, H, -⟩ := exists_hom R (t := 1) (by simp [top]) i
  refine un ((ch.mono bot_le).map_mem_bdy_of_isCh ?_ j)
  have : k (dif P _ _ y) ∈ boundary₂ P (maximalIdeal B) i := Submodule.mem_sup_right (small_map k hy)
  simpa using add_mem (bdy_le_bdy_of_le bot_le (H y)) this

theorem Good.apart (h : Good j c g) (ch : IsChainMapMod ⊥ c g) {I₀ : Ideal B} {a : ℕ} (ap : Apart I₀ I' (a + c)) : Apart I₀ I a :=
  ap.triangle (h.le_max R R' ch) (h.not_apart R R' ch)

theorem Good.cycle (h : Good j c g) (ch : IsChainMapMod ⊥ c g) (ap : Apart I I' c) {i : ℤ} (e : i + c = j) :
    ∃ y ∈ cyc P I i, ∃ ε : P'.X j →ₗ[B] B, (∀ z ∈ boundary₂ P' ⊥ j, ε z ∈ I') ∧ ε (g i j y) = 1 := by
  obtain ⟨l, ε, _, A, hit, co⟩ := h.hit R' ch e
  obtain ⟨x, m, ind⟩ := ap
  obtain ⟨y, hy, un⟩ := hit.cycle R co l m ind e
  obtain ⟨b, hb⟩ := (notMem_maximalIdeal.1 un).exists_left_inv
  exact ⟨y, cyc_mono (span_le m) hy, b • ε, fun z hz => I'.mul_mem_left b (A.co z hz), hb⟩

theorem Good.val (h : Good j c g) (ch : IsChainMapMod ⊥ c g) (ap : Apart I I' c) {Φ : P ⟶ P} {Φ' : P' ⟶ P'} {φ φ' : B} (v : HasVal ⊥ j Φ φ)
    (v' : HasVal ⊥ j Φ' φ') (eq : Inter ⊥ c g Φ Φ') : φ - φ' ∈ I ⊔ I' := by
  obtain ⟨y, hy, ε, co, one⟩ := h.cycle R R' ch ap (sub_add_cancel j c)
  simpa [one] using GoodMapLemmas.IsCocycleModIdeal.boundary₂ (K := I ⊔ I') co le_sup_right
    (((null_sub ch (null_hasVal R v) (null_hasVal R' v') eq).mono bot_le).map_cyc (cyc_mono le_sup_left hy) j)

theorem Good.comp (R'' : IsRes P'' j I'') (h' : Good j c' g') (h : Apart I I' c → Good j c g) (ch : IsChainMapMod ⊥ c g) (ch' : IsChainMapMod ⊥ c' g')
    (ap : Apart I I'' (c + c')) : Good j (c + c') (g' ∘[c] g) := by
  obtain ⟨x, m, ind⟩ := h'.apart R' R'' ch' ap
  have h := h ⟨x, m, ind⟩
  obtain ⟨l, ε, _, A, hit, co⟩ := h.hit R' ch (sub_add_cancel j c)
  obtain ⟨l', ε', _, A', hit', co'⟩ := h'.hit R'' ch' (sub_add_cancel j c')
  obtain ⟨z, hz, un⟩ := hit.cycle R co l m ind (by omega)
  rw [add_comm] at ap
  obtain ⟨x', m', ind'⟩ := (ap.sup_range ind.mem).mono (I' := I ⊓ I')
    (le_trans (by rw [inf_sup_assoc_of_le _ (span_le m)]; exact le_inf le_rfl (h.le R R' ch m ind)) (sup_le_sup_left le_sup_right _)) (inf_le_right.trans l)
  obtain ⟨y, hy, un⟩ := hit'.pull R R' ch (by omega) hz (mt (A.mem l).1 un) co' l' m' ind' (sub_add_cancel _ _) (by omega)
  refine ⟨_, by omega, y, cyc_mono (sup_le (span_le ind'.mem) (span_le ind.mem)) hy, ?_⟩
  rwa [comp_at _ _ _ _ (sub_add_cancel _ _), A'.mem l']

theorem IsKos.good {f : ℕ} {a : Fin (f + 1) → B} {M : Finset (Fin (f + 1)) → Mat P P'} (h : IsKos j a M) (ap : Apart I I' f) :
    ∃ J : Finset _, J.card = f ∧ IsChainMapMod ⊥ f (M J) ∧ Good j f (M J) := by
  obtain ⟨x, m, ind⟩ := ap
  obtain ⟨z, hz⟩ := h.res
  obtain ⟨ε, _, A⟩ := exists_aug R'
  have l := le_max R' hz
  obtain ⟨J, cd, y, hy, un⟩ := GoodMapLemmas.kos R h A.co (mt (A.mem l).2 hz) m ind (sub_add_cancel j f)
  refine ⟨J, cd, fun i k e => ?_, _, sub_add_cancel j f, y, cyc_mono (span_le ind.mem) hy, mt (A.mem l).1 un⟩
  have := h.rel J i k (by omega)
  rw [cd] at this
  rw [this]
  refine sum_mem fun x hx => ?_
  have := Finset.card_insert_of_notMem (Finset.mem_compl.1 hx)
  simp [(insert x J).eq_univ_of_card (by rw [Fintype.card_fin]; omega), h.top]

variable [IsRegularLocalRing (B ⧸ I')] {ψ : B →+* B'} (fl : ψ.Flat) {ι : Mat ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj P) ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj P')}
  (ch : IsChainMapMod ⊥ c ι) (ne : ¬ Null ⊥ c ι)
include fl ch ne

theorem meet_span {x : Fin c → B} (mem : ∀ i, x i ∈ I) (ind : Indep I' x) :
    I ⊔ I' = I' ⊔ .span (Set.range x) ∧ ∀ b, Null ⊥ c (ψ b • ι) ↔ b ∈ I ⊔ I' := by
  have S := isRes_tens R fl
  have S' := isRes_tens R' fl
  generalize (ArtinAllFields.OperatorCalculus.tens ψ).cx.obj P = Q at *
  generalize (ArtinAllFields.OperatorCalculus.tens ψ).cx.obj P' = Q' at *
  obtain ⟨ε, _, A⟩ := exists_aug S'
  have e := sub_add_cancel j c
  have k1 : ∀ b, Null ⊥ c (ψ b • ι) → b ∈ I' ⊔ .span (Set.range x) := fun b h => by_contra fun hb => by
    obtain ⟨a, k, h⟩ := h _ _ e
    rw [Submodule.bot_smul, Submodule.mem_bot, sub_right_comm, sub_eq_zero] at h
    obtain ⟨w, hw⟩ := rees fl S ‹_› mem ind e (u := ε ∘ₗ ι _ j) (fun z hz => A.co _ (ch.map_mem_bdy_of_isCh hz j)) hb (ε ∘ₗ k) fun p => by
      have : ε ((dif Q' _ j ∘ₗ a) p) ∈ _ := A.co.d (sub_add_cancel j 1) (a p)
      rw [← h] at this
      simpa using this
    exact ne (null_of_top S S' ch A e w hw)
  have k2 : ∀ b ∈ I ⊔ I', Null ⊥ c (ψ b • ι) := fun b h => by
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 h
    simpa using null_sub ch (null_hasVal S (hasVal_zero S (Ideal.mem_map_of_mem ψ hs)))
      (null_hasVal S' (hasVal_zero S' (Ideal.mem_map_of_mem ψ (neg_mem ht)))) (inter_iff.2 (by simp))
  have E : I ⊔ I' = I' ⊔ .span (Set.range x) := le_antisymm (fun b h => k1 b (k2 b h)) (sup_le le_sup_right (le_sup_of_le_left (span_le mem)))
  exact ⟨E, fun b => ⟨fun h => E.ge (k1 b h), k2 b⟩⟩

theorem meet_regular {w : B} (hw : w ∉ I' ⊔ maximalIdeal B ^ 2) (ap : Apart I (I' ⊔ .span {w}) c) :
    IsRegularLocalRing (B ⧸ I ⊔ I') ∧ w ∉ I ⊔ I' ⊔ maximalIdeal B ^ 2 := by
  obtain ⟨x, m, ind⟩ := ap
  have h : Indep I' x := ind.anti (le_sup_of_le_left le_sup_left)
  rw [(meet_span R R' fl ch ne m h).1]
  exact ⟨h.regular, ind.notMem hw⟩

theorem meet_val (ap : Apart I I' c) {Φ : P ⟶ P} {Φ' : P' ⟶ P'} {φ φ' : B} (v : HasVal ⊥ j Φ φ) (v' : HasVal ⊥ j Φ' φ')
    (eq : Inter ⊥ c ι ((ArtinAllFields.OperatorCalculus.tens ψ).cx.map Φ) ((ArtinAllFields.OperatorCalculus.tens ψ).cx.map Φ')) : φ - φ' ∈ I ⊔ I' := by
  obtain ⟨x, m, ind⟩ := ap
  rw [← (meet_span R R' fl ch ne m ind).2, map_sub]
  refine null_sub ch ?_ ?_ eq
  · by_cmat (null_hasVal R v).coeff (ArtinAllFields.OperatorCalculus.tens ψ) (𝔠 := ⊥) (by simp)
  · by_cmat (null_hasVal R' v').coeff (ArtinAllFields.OperatorCalculus.tens ψ) (𝔠 := ⊥) (by simp)

end
end ArtinAllFields.EF.RankInduction₂.Ex
