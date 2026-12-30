import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Fair
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Codimension
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.VersalLevel.VersalPoints
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.VersalLevel.Cone
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b c k : ℕ} {S T : D.K.Lev}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 O D.K n)} {C : Cut n}
  (e : C.k' = 0) (y : IsBase A 𝔶)
include e y

theorem eventually_fair_sum_cone (b) : ∀ᶠ S in high A, ∀ᶠ T in high A, ∀ 𝔰 z, Clear (C.c + b) 𝔶 S 𝔰 → Btw ((zeroSetCondition D (C.c + b) {C.edge}).all O n S) z 𝔰 →
    (∀ j : Fin n, j.1 ≠ C.edge → (uS O D.K n).t j ∉ z) → VersalConsequences C (C.c + b) T (sum C z) := by
  filter_upwards [high_le far_isLevel, high_le far_L1, high_le y.eventually_isUnobstructed] with S lv l1 (U : IsUnobstructed₃ 𝔶 S)
  let 𝔠 := zeroSetCondition D (C.c + b) {C.edge}
  have N := U.nice (𝔠 := 𝔠) (U.at_of_std VersalLevel.std_cone)
  have : IsCNL (_ ⧸ 𝔠.all O n S) := Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := sols O n S) le_sup_left N.ge N.prime
  have : IsLocalHom (Ideal.Quotient.mk (𝔠.all O n S)) := .of_surjective _ Ideal.Quotient.mk_surjective
  filter_upwards [high_le (VersalLevel.eventually_vers_of_good e y (𝔠 := 𝔠) rfl trivial lv.1 l1 (Ideal.Quotient.mk (𝔠.all O n S)) Ideal.mk_ker.ge), high_le (far_ge lv.1),
    fair_of_isVersal e y b] with T V (le : S ≤ T) F 𝔰 z h w t
  have q := w.prime
  have mono : (zer D (C.c + b) {C.edge}).all O n T ≤ 𝔠.all O n S := VersalLevel.cone_mono (P := False) le_rfl (fun _ => trivial) le
  have ed := VersalLevel.edge_le (O := O) (S := T) (C := C) (𝔠 := zer D (C.c + b) {C.edge}) rfl
  have ge := sums_le_sum (mono.trans w.ge)
  have ge' := ed.trans (zero_condition_all_le_sums.trans ge)
  have : IsCNL (_ ⧸ z) := Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := 𝔠.all O n S) w.ge le_rfl q
  have : IsCNL (_ ⧸ sum C z) := Smo.isCompleteNoetherianLocal_quotient_of_le (le_sup_left.trans ge') le_rfl (q.comap _)
  have loc : IsLocalHom (Ideal.Quotient.mk z) := .of_surjective _ Ideal.Quotient.mk_surjective
  have (B : Type) [CommRing B] [IsDomain B] : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (φ : B →+* K), Function.Injective φ :=
    ⟨AlgebraicClosure (FractionRing B), inferInstance, inferInstance, (algebraMap (FractionRing B) _).comp (algebraMap B _),
      (algebraMap (FractionRing B) _).injective.comp (IsFractionRing.injective B _)⟩
  obtain ⟨K, _, _, φ, inj⟩ := this (𝒰 O D.K n ⧸ z)
  have ker : RingHom.ker (φ.comp (Ideal.Quotient.mk z)) = z := (RingHom.ker_comp_of_injective _ inj).trans Ideal.mk_ker
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast _ p).symm.trans (ker.ge (w.ge (VersalLevel.p_mem trivial))))
  have v : VersalLevel.IsVersalPoint T C _ (Ideal.Quotient.mk z) φ :=
    (VersalLevel.vers_comp_iff e (ed.trans (mono.trans Ideal.mk_ker.ge)) Ideal.Quotient.mk_surjective (Ideal.Quotient.factor w.ge) loc φ).2 (V K _
      (show VersalLevel.Good 𝔶 C (RingHom.ker (φ.comp (Ideal.Quotient.mk z))) by
        rw [ker]; exact ⟨w.le.trans h.le, fun v i j ne => (h.avoids 0 v ne).imp fun _ a b => a (w.le b), t⟩))
  rw [VersalLevel.IsVersalPoint, ← VersalLevel.quotRep_sum e (le_sup_right.trans (ed.trans (mono.trans (w.ge.trans ker.ge))))] at v
  let g : 𝒰 O D.K n ⧸ sum C z →+* 𝒰 O D.K n ⧸ z := Ideal.quotientMap z (sumMap O D C).toRingHom le_rfl
  let := (φ.comp g).toAlgebra
  exact F 𝔰 _ (h.mono le) ⟨q.comap _, ge, Ideal.comap_mono w.le⟩ K (inj.comp (Ideal.quotientMap_injective (f := (sumMap O D C).toRingHom)))
    ((VersalLevel.vers_comp_iff e (ge'.trans Ideal.mk_ker.ge) Ideal.Quotient.mk_surjective g ⟨fun r u => .of_map (sumMap O D C) r (loc.1 _ u)⟩ φ).1 v)

theorem fair_sum_of_codim_le_one (b) : ∀ᶠ S in high A, ∀ᶠ T in high A, ∀ 𝔰 z, Clear (C.c + b) 𝔶 S 𝔰 → Btw ((zeroSetCondition D (C.c + b) {C.edge}).all O n S) z 𝔰 →
    codim ((zeroSetCondition D (C.c + b) {C.edge}).all O n S) z ≤ 1 → (∀ j : Fin n, j.1 ≠ C.edge → (uS O D.K n).t j ∉ z) → VersalConsequences C (C.c + b) T (sum C z) :=
  (eventually_fair_sum_cone e y b).mono fun _ H => H.mono fun _ H 𝔰 z h w _ => H 𝔰 z h w

theorem reach (b) (hS : D.IsLevel A.set S) : ∀ᶠ T in high A, ∀ 𝔰 x, Clear (C.c + b) 𝔶 S 𝔰 → Btw ((zer D (C.c + b) {C.edge}).all O n T) x 𝔰 →
    codim ((zer D (C.c + b) {C.edge}).all O n T) x ≤ 1 → ∃ 𝔰₀, Seed (C.c + b) 𝔶 T 𝔰₀ ∧ (x ≤ 𝔰₀ ∨
      (p : 𝒰 O D.K n) ∉ x ∧ (∀ j : Fin n, j.1 ≠ C.edge → (uS O D.K n).t j ∉ x) ∧ ∃ 𝔵, Btw (sum C x) 𝔵 (sum C 𝔰) ∧ Simple C T 𝔵 ∧
        ∀ 𝔮, Btw (sums O C (C.c + b) T) 𝔮 (sum C x) → 𝔮 ≠ sum C x → 𝔮 ≤ sum C 𝔰₀ ∨ ∃ 𝔵₁, Btw 𝔮 𝔵₁ 𝔵 ∧ Easy C T 𝔵₁) := by
  have large : ∀ᶠ S in high A, S.Large := mem_inf_of_right (mem_principal_self _)
  obtain ⟨S', ⟨F, lg'⟩, sd, (le : S ≤ S'), ⟨lv, -⟩, U'⟩ :=
    (((eventually_fair_sum_cone e y b).and large).and ((seed_locus y (C.c + b)).and (((far_ge hS).and (far_isLevel.and y.eventually_isUnobstructed)).filter_mono high_le))).exists
  filter_upwards [F, ((far_ge lv).and (far_isLevel.and y.eventually_isUnobstructed)).filter_mono high_le, large, codim_sum e y b, sums_smooth e y b]
  rintro T F ⟨le', ⟨lvT, dp⟩, U⟩ lg cs sm 𝔰 x h' w c
  replace h' := h'.mono le
  have h := h'.mono le'
  generalize (zeroSetCondition D (C.c + b) .univ).diag.locus 𝔶 S' = 𝔰₀ at sd
  have s₀ := sd T lvT lg le'
  refine ⟨𝔰₀, s₀, or_iff_not_imp_left.2 fun no => ?_⟩
  obtain ⟨z, wz, xz, cz⟩ := exists_codim_one (J := (zeroSetCondition D (C.c + b) {C.edge}).all O n S') (h.regAt U (Z := {C.edge}) (VersalLevel.clear_btw h))
    (VersalLevel.cone_mono (P := False) le_rfl (fun _ => trivial) le') (VersalLevel.clear_btw h').ge w c
  have ch : (p : 𝒰 O D.K n) ∉ x := fun m => no (VersalLevel.le_clear h U w c (.inl ⟨id, m⟩) s₀.toClear)
  have t (j : Fin n) (a : j.1 ≠ C.edge) : (uS O D.K n).t j ∉ z := fun m =>
    no (xz.trans (VersalLevel.le_clear h' U' wz cz (.inr ⟨j, a, m⟩) (sd S' lv lg' le_rfl).toClear))
  replace F := F 𝔰 z h' wz t
  have ps {I : Ideal (𝒰 O D.K n)} : (p : 𝒰 O D.K n) ∈ sum C I ↔ (p : 𝒰 O D.K n) ∈ I := by rw [Ideal.mem_comap, map_natCast]
  have krull {𝔮 𝔵 : Ideal (𝒰 O D.K n)} (ge : sums O C (C.c + b) T ≤ 𝔮) (q : 𝔵.IsPrime) (l : 𝔮 ≤ 𝔵) (m : (p : 𝒰 O D.K n) ∈ 𝔵) :=
    haveI := FlaggedLoci.noeth (I := sols O n T) (le_sup_left.trans (zero_condition_all_le_sums.trans ge)) inferInstance
    VersalLevel.krull l m
  have q := w.prime
  have ge := sums_le_sum w.ge
  obtain ⟨𝔵, w𝔵, p𝔵, c𝔵⟩ := krull ge (wz.prime.comap (sumMap O D C)) (Ideal.comap_mono xz) (ps.2 (wz.ge (VersalLevel.p_mem trivial)))
  obtain ⟨r₀, r₁, cd⟩ := cs 𝔰 x h w ch fun j a m => t j a (xz m)
  obtain ⟨si, three⟩ := F.simple (sum C x) 𝔵 ge (ps.not.2 ch) w𝔵 p𝔵 c𝔵 r₀ r₁ (cd.trans (add_le_add (add_le_add c le_rfl) le_rfl))
  have up : 𝔵 ≤ sum C 𝔰 := w𝔵.le.trans (Ideal.comap_mono wz.le)
  refine ⟨ch, fun j a m => t j a (xz m), 𝔵, ⟨w𝔵.prime, w𝔵.ge, up⟩, si, fun 𝔮 w𝔮 ne => or_iff_not_imp_right.2 fun hard => ?_⟩
  obtain ⟨𝔵₁, w₁, p₁, c₁⟩ := krull w𝔮.ge w𝔵.prime (w𝔮.le.trans w𝔵.ge) p𝔵
  have ge₁ := w𝔮.ge.trans w₁.ge
  have g₁ := VersalLevel.generic (Z := {C.edge}) (P := True) h U ⟨wz.prime, (VersalLevel.cone_mono le_rfl id le').trans wz.ge, wz.le⟩
  have g₁' := (VersalLevel.cone_mono (P := False) le_rfl (fun _ => trivial) le_rfl).trans g₁.ge
  have g₀ := VersalLevel.generic (Z := {C.edge}) (P := False) h U w
  have q₀ := g₀.prime
  obtain ⟨r₀, r₁, -⟩ := cs 𝔰 _ h ⟨q₀, g₀.ge, g₀.le.trans w.le⟩ (fun m => ch (g₀.le m)) fun j a m => t j a (xz (g₀.le m))
  refine w₁.ge.trans ((F.least 𝔵₁ _ ⟨w₁.prime, ge₁, w₁.le.trans w𝔵.le⟩ ⟨g₁.prime.comap _, sums_le_sum g₁', Ideal.comap_mono g₁.le⟩
    ⟨p₁, ps.2 (g₁.ge (VersalLevel.p_mem trivial))⟩ (fun a => hard ⟨𝔵₁, w₁, a⟩) ?_ ?_).trans (Ideal.comap_mono (VersalLevel.generic s₀.toClear U (VersalLevel.clear_btw s₀.toClear)).le))
  · exact not_easy e dp lg (sums_le_sum g₀.ge) (fun m => ch (g₀.le (ps.1 m))) r₀ r₁ (g₁.prime.comap _)
      (Ideal.comap_mono (VersalLevel.generic h U ⟨g₁.prime, g₁', g₁.le.trans wz.le⟩).le)
  · exact (VersalLevel.codim_le_add ((sm 𝔰 h).regAt (.of_ringEquiv (RingEquiv.quotientBot O).symm)) ⟨w𝔮.prime, w𝔮.ge, w₁.ge⟩ ⟨w₁.prime, ge₁, w₁.le.trans up⟩).trans
      ((add_le_add le_rfl c₁).trans ((VersalLevel.codim_succ w𝔮 (q.comap _) ne).trans three))

end ArtinAllFields.EF.RankInduction₂.Purity₃
