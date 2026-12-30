import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.ZpModules

noncomputable section

namespace ArtinSoluble

open IsLocalRing

variable {p : ℕ} {ι A B C G H : Type} [CommRing A] [CommRing B] [CommRing C] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H]

namespace Iwasawa

instance instFaithfulSMul : FaithfulSMul A (Iwasawa A G) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 (Function.LeftInverse.injective (g := aug A G) (aug A G).commutes)
instance instNontrivial [Nontrivial A] : Nontrivial (Iwasawa A G) := (aug A G).toRingHom.domain_nontrivial
instance [CharP A p] : CharP (Iwasawa A G) p := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective A _) p
instance instCharZero [CharZero A] : CharZero (Iwasawa A G) := (aug A G).toRingHom.charZero

instance isLocalHom_algebraMap : IsLocalHom (algebraMap A (Iwasawa A G)) := ⟨fun a h => by simpa using h.map (aug A G)⟩

@[simp] theorem aug_push (φ : G →ₜ* H) (x : Iwasawa A G) : aug A H (push A φ x) = aug A G x := by
  obtain ⟨U, h⟩ := exists_level φ ⊤
  rw [aug_eq ⊤, aug_eq U, proj_push φ U ⊤ h]
  induction proj U x using Level.induction with
  | single g a => rw [levelMap_single, evalLevel_single, evalLevel_single]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp] theorem aug_mapCoeff (f : A →+* B) (x : Iwasawa A G) : aug B G (mapCoeff G f x) = f (aug A G x) := by
  rw [aug_eq ⊤, aug_eq ⊤, proj_mapCoeff]
  induction proj ⊤ x using Level.induction with
  | single g a => rw [MonoidAlgebra.mapRingHom_single, evalLevel_single, evalLevel_single]; simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem push_symm_push (e : G ≃ₜ* H) (x : Iwasawa A G) :
    push A (e.symm : H →ₜ* G) (push A (e : G →ₜ* H) x) = x := by
  rw [push_push, show (e.symm : H →ₜ* G).comp (e : G →ₜ* H) = .id G from ContinuousMonoidHom.ext e.symm_apply_apply, push_id]

variable (A) in
def pushEquiv (e : G ≃ₜ* H) : Iwasawa A G ≃ₐ[A] Iwasawa A H :=
  AlgEquiv.ofAlgHom (push A (e : G →ₜ* H)) (push A (e.symm : H →ₜ* G)) (AlgHom.ext (push_symm_push e.symm))
    (AlgHom.ext (push_symm_push e))

@[simp] theorem pushEquiv_apply (e : G ≃ₜ* H) (x : Iwasawa A G) : pushEquiv A e x = push A (e : G →ₜ* H) x := rfl


theorem coeff_proj_mapCoeff (f : A →+* B) (x : Iwasawa A G) (U : OpenSubgroup G) (g) :
    (proj U (mapCoeff G f x)).coeff g = f ((proj U x).coeff g) := by simp

theorem ext_coeff {x y : Iwasawa A G} (h : ∀ U g, (proj U x).coeff g = (proj U y).coeff g) : x = y :=
  ext fun U => by ext g; exact h U g

theorem mapCoeff_injective {f : A →+* B} (hf : Function.Injective f) : Function.Injective (mapCoeff G f) := fun x y h =>
  ext_coeff fun U g => hf (by rw [← coeff_proj_mapCoeff, h, coeff_proj_mapCoeff])

theorem eq_zero_of_forall_mapCoeff {B : ι → Type} [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i)
    (hf : ∀ a, (∀ i, f i a = 0) → a = 0) {x : Iwasawa A G} (h : ∀ i, mapCoeff G (f i) x = 0) : x = 0 :=
  ext_coeff fun U g => (hf _ fun i => by rw [← coeff_proj_mapCoeff, h]; simp).trans (by simp)

theorem coeff_proj_algebraMap_mul (a : A) (x : Iwasawa A G) (U : OpenSubgroup G) (g) :
    (proj U (algebraMap A _ a * x)).coeff g = a * (proj U x).coeff g := by
  rw [← Algebra.smul_def, map_smul]; simp

theorem algebraMap_mem_nonZeroDivisors {a : A} (h : a ∈ nonZeroDivisors A) :
    algebraMap A (Iwasawa A G) a ∈ nonZeroDivisors _ :=
  mem_nonZeroDivisors_iff_left.2 fun x hx => ext_coeff fun U g =>
    (h.1 _ (by rw [← coeff_proj_algebraMap_mul, hx]; simp)).trans (by simp)

theorem of_injective [Nontrivial A] [IsFiniteZpModule p G] : Function.Injective (of A : G → _) :=
  (injective_iff_map_eq_one _).2 fun g h => IsFiniteZpModule.eq_one fun U => (QuotientGroup.eq_one_iff (N := U.toSubgroup) g).1 <|
    MonoidAlgebra.of_injective (R := A) (by simpa [MonoidAlgebra.one_def] using congrArg (proj U) h)

theorem exists_proj_eq (U : OpenSubgroup G) (S : Subring (Iwasawa A G)) (hA : ∀ a, algebraMap A _ a ∈ S)
    (hG : ∀ g, of A g ∈ S) (y : Level A U) : ∃ x ∈ S, proj U x = y := by
  induction y using Level.induction with
  | single g a => exact ⟨_, S.mul_mem (hA a) (hG g), by simp⟩
  | add x y hx hy =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨_, S.add_mem hx hy, map_add ..⟩

theorem proj_surjective (U : OpenSubgroup G) : Function.Surjective (proj (A := A) U) := fun y =>
  (exists_proj_eq U ⊤ (fun _ => trivial) (fun _ => trivial) y).imp fun _ h => h.2

theorem push_eq_zero_iff [IsFiniteZpModule p G] [IsFiniteZpModule p H] (φ : G →ₜ* H) (x : Iwasawa A G) :
    push A φ x = 0 ↔ ∀ U : OpenSubgroup G, {g | φ g = 1} ⊆ U → proj U x = 0 := by
  refine ⟨fun h U hU => ?_, fun h => ext fun V => ?_⟩
  · obtain ⟨V, hV⟩ := IsFiniteZpModule.exists_openSubgroup
      ((U.isOpen.isClosed_compl.isCompact.image (map_continuous φ)).isClosed.compl_mem_nhds
        (x := 1) fun ⟨g, hg, e⟩ => hg (hU e))
    have hle : V.comap φ.toMonoidHom φ.continuous ≤ U := fun g hg => by_contra fun hn => hV hg ⟨g, hn, rfl⟩
    have hi : Function.Injective (levelMap A φ _ V (mem_of_mem_comap φ V)) :=
      MonoidAlgebra.mapDomain_injective ((injective_iff_map_eq_one _).2 fun g => QuotientGroup.induction_on g
        fun g hg => (QuotientGroup.eq_one_iff g).2 ((QuotientGroup.eq_one_iff (φ g)).1 hg))
    rw [← transition_proj hle, (map_eq_zero_iff _ hi).1 ((proj_push φ _ V _ x).symm.trans (by rw [h, map_zero])), map_zero]
  · rw [proj_push φ _ V (mem_of_mem_comap φ V), h _ fun g (hg : φ g = 1) => (show φ g ∈ V from hg ▸ one_mem V),
      map_zero, map_zero]

theorem push_injective [IsFiniteZpModule p G] [IsFiniteZpModule p H] {φ : G →ₜ* H} (h : Function.Injective φ) :
    Function.Injective (push A φ) :=
  (injective_iff_map_eq_zero _).2 fun x hx => ext fun U => ((push_eq_zero_iff φ x).1 hx U fun g hg => by
    rw [(map_eq_one_iff φ h).1 hg]; exact one_mem U).trans (map_zero _).symm

theorem AdicCont.one (J : Ideal B) : AdicCont J (1 : G →* Bˣ) := fun _ => ⟨⊤, by simp⟩

theorem AdicCont.mul {J : Ideal B} {χ η : G →* Bˣ} (h : AdicCont J χ) (h' : AdicCont J η) : AdicCont J (χ * η) := fun n => by
  obtain ⟨U, hU⟩ := h n
  obtain ⟨V, hV⟩ := h' n
  exact ⟨U ⊓ V, fun g hg => by simpa using Ideal.mul_sub_mul_mem _ (hU g hg.1) (hV g hg.2)⟩

theorem AdicCont.inv {J : Ideal B} {χ : G →* Bˣ} (h : AdicCont J χ) : AdicCont J χ⁻¹ := fun n => (h n).imp fun U hU g hg => by
  simpa [mul_sub] using neg_mem (Ideal.mul_mem_left _ ((χ g)⁻¹ : Bˣ).1 (hU g hg))

theorem AdicCont.comp {J : Ideal B} {χ : H →* Bˣ} (h : AdicCont J χ) (φ : G →ₜ* H) :
    AdicCont J (χ.comp φ.toMonoidHom) := fun n => by
  obtain ⟨V, hV⟩ := h n
  obtain ⟨U, hU⟩ := exists_level φ V
  exact ⟨U, fun g hg => hV _ (hU g hg)⟩

theorem pow_le_comap {J : Ideal B} {J' : Ideal C} {f : B →+* C} (hf : J.map f ≤ J') (n : ℕ) : J ^ n ≤ (J' ^ n).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]; exact Ideal.pow_right_mono hf n

theorem AdicCont.map {J : Ideal B} {J' : Ideal C} {χ : G →* Bˣ} (h : AdicCont J χ) (f : B →+* C)
    (hf : J.map f ≤ J') : AdicCont J' ((Units.map f.toMonoidHom).comp χ) := fun n => (h n).imp fun U hU g hg => by
  simpa using pow_le_comap hf n (hU g hg)

theorem AdicCont.of_isOpen_ker (J : Ideal B) {χ : G →* Bˣ} (h : IsOpen (χ.ker : Set G)) : AdicCont J χ :=
  fun _ => ⟨⟨χ.ker, h⟩, fun g (hg : χ g = 1) => by simp [hg]⟩

theorem pow_pow_sub_one_mem {J : Ideal B} (hp : (p : B) ∈ J) {x : B} (h : x - 1 ∈ J) (n : ℕ) : x ^ p ^ n - 1 ∈ J ^ n := by
  have := SModEq.sub_mem.1 (SModEq.pow_pow_add_one hp (SModEq.sub_mem.2 h) n)
  rw [one_pow] at this
  exact Ideal.pow_le_pow_right n.le_succ this

theorem AdicCont.of_sub_one_mem [IsFiniteZpModule p G] {J : Ideal B} (hp : (p : B) ∈ J) {χ : G →* Bˣ}
    (h : ∀ g, (χ g : B) - 1 ∈ J) : AdicCont J χ := fun n =>
  ⟨⟨_, IsFiniteZpModule.isOpen_range_pow G n⟩, by rintro _ ⟨g, rfl⟩; simpa using pow_pow_sub_one_mem hp (h g) n⟩

theorem sub_one_mem_radical_of_pow (hpp : p.Prime) {J : Ideal B} (hp : (p : B) ∈ J) {x : B} {n : ℕ}
    (h : x ^ p ^ n - 1 ∈ J) : x - 1 ∈ J.radical := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hpp (x - 1) 1 n
  rw [sub_add_cancel] at hr
  refine ⟨p ^ n, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h hp ⊢
  rw [map_natCast] at hp
  simpa [hr, hp] using h

theorem AdicCont.sub_one_mem_radical [IsFiniteZpModule p G] {J : Ideal B} (hp : (p : B) ∈ J) {χ : G →* Bˣ}
    (h : AdicCont J χ) (g : G) : (χ g : B) - 1 ∈ J.radical := by
  obtain ⟨U, hU⟩ := h 1
  obtain ⟨n, hn⟩ := IsFiniteZpModule.pow_mem U g
  exact sub_one_mem_radical_of_pow (n := n) (IsFiniteZpModule.prime G) hp (by simpa using hU _ hn)

theorem adicCont_iff_continuous [IsTopologicalGroup G] [TopologicalSpace B] {J : Ideal B} (hJ : IsAdic J)
    (χ : G →* Bˣ) : AdicCont J χ ↔ Continuous fun g => (χ g : B) := by
  have hb := hJ.hasBasis_nhds_zero
  have : IsTopologicalRing B := by
    obtain rfl : _ = _ := hJ
    exact J.nonarchimedean.1
  have key : (Continuous fun g => (χ g : B)) ↔ ∀ n : ℕ, ∀ᶠ g in nhds 1, (χ g : B) - 1 ∈ J ^ n := by
    have := hb.tendsto_right_iff (f := fun g => (χ g : B) - 1) (la := nhds 1)
    simp only [tendsto_sub_nhds_zero_iff, true_implies, SetLike.mem_coe] at this
    rw [← this]
    exact ⟨fun h => h.tendsto' 1 1 (by simp), fun h => continuous_of_tendsto_nhds_one ((Units.coeHom B).comp χ) h⟩
  rw [key]
  refine forall_congr' fun n => ⟨fun ⟨U, hU⟩ => Filter.mem_of_superset U.mem_nhds_one hU, fun h => ?_⟩
  exact ⟨⟨((Ideal.Quotient.mk (J ^ n)).toMonoidHom.comp ((Units.coeHom B).comp χ)).ker,
    Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset h fun g hg => Ideal.Quotient.eq.2 hg)⟩,
    fun g hg => Ideal.Quotient.eq.1 hg⟩

theorem eval_push (f : A →+* B) (J : Ideal B) [IsAdicComplete J B] (χ : H →* Bˣ) (hχ : AdicCont J χ) (φ : G →ₜ* H)
    (x : Iwasawa A G) : eval f J χ hχ (push A φ x) = eval f J _ (hχ.comp φ) x := eq_of_forall_mk_eq J fun n => by
  obtain ⟨V, hV⟩ := hχ n
  obtain ⟨U, hU⟩ := exists_level φ V
  have h : ∀ g ∈ U, (χ.comp φ.toMonoidHom g : B) - 1 ∈ J ^ n := fun g hg => hV _ (hU g hg)
  rw [mk_eval _ _ _ _ n V hV, mk_eval _ _ _ _ n U h, proj_push φ U V hU]
  induction proj U x using Level.induction with
  | single g a => rw [levelMap_single, evalMod_single, evalMod_single]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem eval_mapCoeff (f : A →+* B) (f' : B →+* C) (J : Ideal C) [IsAdicComplete J C] (χ : G →* Cˣ)
    (hχ : AdicCont J χ) (x : Iwasawa A G) : eval f' J χ hχ (mapCoeff G f x) = eval (f'.comp f) J χ hχ x := eq_of_forall_mk_eq J fun n => by
  obtain ⟨U, h⟩ := hχ n
  rw [mk_eval _ _ _ _ n U h, mk_eval _ _ _ _ n U h, proj_mapCoeff]
  induction proj U x using Level.induction with
  | single g a => rw [MonoidAlgebra.mapRingHom_single, evalMod_single, evalMod_single]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem map_eval (f : A →+* B) (f' : B →+* C) (J : Ideal B) (J' : Ideal C) [IsAdicComplete J B] [IsAdicComplete J' C]
    (hf : J.map f' ≤ J') (χ : G →* Bˣ) (hχ : AdicCont J χ) (x : Iwasawa A G) :
    f' (eval f J χ hχ x) = eval (f'.comp f) J' _ (hχ.map f' hf) x := eq_of_forall_mk_eq J' fun n => by
  obtain ⟨U, hU⟩ := hχ n
  have h : ∀ g ∈ U, ((Units.map f'.toMonoidHom).comp χ g : C) - 1 ∈ J' ^ n := fun g hg => by
    simpa using pow_le_comap hf n (hU g hg)
  rw [← Ideal.quotientMap_mk (H := pow_le_comap hf n), mk_eval _ _ _ _ n U hU, mk_eval _ _ _ _ n U h]
  induction proj U x using Level.induction with
  | single g a => rw [evalMod_single, evalMod_single]; simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem eval_eq_evalLevel (f : A →+* B) (J : Ideal B) [IsAdicComplete J B] (χ : G →* Bˣ) (hχ : AdicCont J χ)
    (U : OpenSubgroup G) (h : ∀ g ∈ U, χ g = 1) (x : Iwasawa A G) :
    eval f J χ hχ x = evalLevel f χ U h (proj U x) := eq_of_forall_mk_eq J fun n => by
  have h' : ∀ g ∈ U, (χ g : B) - 1 ∈ J ^ n := fun g hg => by simp [h g hg]
  rw [mk_eval _ _ _ _ n U h']
  exact (map_evalLevel ..).symm

theorem eval_one (f : A →+* B) (J : Ideal B) [IsAdicComplete J B] (h) (x : Iwasawa A G) :
    eval f J 1 h x = f (aug A G x) := by
  rw [eval_eq_evalLevel f J 1 h ⊤ (fun _ _ => rfl), aug_eq ⊤]
  induction proj ⊤ x using Level.induction with
  | single g a => rw [evalLevel_single, evalLevel_single]; simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem exists_char_padicInt [Fact p.Prime] (J : Ideal B) [IsAdicComplete J B] (hp : (p : B) ∈ J) {b : B} (hb : b - 1 ∈ J) :
    ∃ χ : Multiplicative ℤ_[p] →* Bˣ, (∀ x, (χ x : B) - 1 ∈ J) ∧ (χ (.ofAdd 1) : B) = b := by
  have h1 : ∀ n k l : ℕ, (k : ZMod (p ^ n)) = l → Ideal.Quotient.mk (J ^ n) (b ^ k) = Ideal.Quotient.mk _ (b ^ l) :=
    fun n k l h => by
      rw [map_pow, map_pow]
      exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff ..).1 h) (Ideal.Quotient.eq.2 (pow_pow_sub_one_mem hp hb n))
  have : ∀ a : ℤ_[p], ∃ E : B, ∀ n k : ℕ, a.toZModPow n = k → Ideal.Quotient.mk (J ^ n) E = Ideal.Quotient.mk _ (b ^ k) := by
    intro a
    obtain ⟨E, hE⟩ := IsPrecomplete.prec (I := J) inferInstance (f := fun n => b ^ (a.toZModPow n).val) fun {m n} h => by
      rw [smul_eq_mul, Ideal.mul_top]
      exact h1 _ _ _ (by simp [PadicInt.cast_toZModPow _ _ h])
    simp only [smul_eq_mul, Ideal.mul_top] at hE
    exact ⟨E, fun n k h => Eq.trans (hE n).symm (h1 _ _ _ (by rw [ZMod.natCast_zmod_val, h]))⟩
  choose E hE using this
  have hE' := fun a n => hE a n _ (ZMod.natCast_zmod_val _).symm
  refine ⟨MonoidHom.toHomUnits ⟨⟨fun x => E x.toAdd, ?_⟩, fun x y => ?_⟩, fun x => ?_, ?_⟩
  · exact eq_of_forall_mk_eq J fun n => by simpa using hE 0 n 0 (by simp)
  · refine eq_of_forall_mk_eq J fun n => ?_
    dsimp only
    rw [RingHom.map_mul, hE' x.toAdd, hE' y.toAdd, ← map_mul, ← pow_add]
    exact hE _ _ _ (by simp)
  · have := Ideal.Quotient.eq.1 (hE' x.toAdd 1)
    simpa using J.add_mem ((pow_one J).le this) (J.mem_of_dvd (sub_one_dvd_pow_sub_one b (x.toAdd.toZModPow 1).val) hb)
  · exact eq_of_forall_mk_eq J fun n => by simpa using hE 1 n 1 (by simp)

theorem _root_.ArtinSoluble.IsFreeFamily.exists_char [Fact p.Prime] [Finite ι] {g : ι → G} (hg : IsFreeFamily p g)
    (J : Ideal B) [IsAdicComplete J B] (hp : (p : B) ∈ J) (b : ι → B) (hb : ∀ i, b i - 1 ∈ J) :
    ∃ χ : G →* Bˣ, AdicCont J χ ∧ (∀ x, (χ x : B) - 1 ∈ J) ∧ ∀ i, (χ (g i) : B) = b i := by
  have := Fintype.ofFinite ι
  choose π h1 h0 using hg
  choose χ hχ hχ1 using fun i => exists_char_padicInt J hp (hb i)
  refine ⟨∏ i, (χ i).comp (π i).toMonoidHom, Finset.prod_induction _ _ (fun _ _ => AdicCont.mul) (.one J)
    fun i _ => (AdicCont.of_sub_one_mem hp (hχ i)).comp _, fun x => ?_, fun i => ?_⟩
  · simp only [← Ideal.Quotient.eq] at hχ ⊢
    simp [hχ]
  · rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single i]
    · simp [h1, hχ1]
    · intro j _ hj; simp [h0 j i hj.symm]
    · simp

variable (A) in
def toGroupRing {Υ : Type} [CommGroup Υ] (φ : G →* Υ) (h : IsOpen (φ.ker : Set G)) :
    Iwasawa A G →ₐ[A] MonoidAlgebra A Υ :=
  (MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.kerLift φ)).comp (proj ⟨φ.ker, h⟩)

@[simp] theorem toGroupRing_of {Υ : Type} [CommGroup Υ] (φ : G →* Υ) (h : IsOpen (φ.ker : Set G)) (g : G) :
    toGroupRing A φ h (of A g) = MonoidAlgebra.single (φ g) 1 := MonoidAlgebra.mapDomain_single

theorem toGroupRing_bijective [DiscreteTopology G] :
    Function.Bijective (toGroupRing A (MonoidHom.id G) (isOpen_discrete _)) := by
  let F := MonoidAlgebra.lift A (Iwasawa A G) G (of A)
  have h : (toGroupRing A (MonoidHom.id G) (isOpen_discrete _)).comp F = AlgHom.id _ _ :=
    (MonoidAlgebra.lift A _ G).symm.injective (MonoidHom.ext fun g => by simp [F])
  refine ⟨fun x y e => ext fun U => ?_, fun y => ⟨F y, DFunLike.congr_fun h y⟩⟩
  let V : OpenSubgroup G := ⟨(MonoidHom.id G).ker, isOpen_discrete _⟩
  have hV : V ≤ U := fun g (hg : g = 1) => hg ▸ one_mem U
  have : proj V x = proj V y := MonoidAlgebra.mapDomain_injective (QuotientGroup.kerLift_injective (MonoidHom.id G)) e
  rw [← transition_proj hV, this, transition_proj]


def levelMapAdd (ℓ : B →+ C) (U : OpenSubgroup G) : Level B U →+ Level C U :=
  AddMonoidHom.mk' (fun x => .ofCoeff (x.coeff.mapRange ℓ ℓ.map_zero)) fun x y => by ext; simp

theorem coeff_levelMapAdd (ℓ : B →+ C) (U : OpenSubgroup G) (x g) : (levelMapAdd ℓ U x).coeff g = ℓ (x.coeff g) := rfl

@[simp] theorem levelMapAdd_single (ℓ : B →+ C) (U : OpenSubgroup G) (g) (b : B) :
    levelMapAdd ℓ U (.single g b) = .single g (ℓ b) := by
  classical
  ext; simp [coeff_levelMapAdd, Finsupp.single_apply, apply_ite ℓ]

variable (G) in
theorem exists_mapAdd (ℓ : B →+ C) : ∃ L : Iwasawa B G →+ Iwasawa C G,
    ∀ x (U : OpenSubgroup G) g, (proj U (L x)).coeff g = ℓ ((proj U x).coeff g) := by
  refine ⟨AddMonoidHom.mk' (fun x => mk (fun U => levelMapAdd ℓ U (proj U x)) fun U V h => ?_)
    fun x y => ext fun U => ?_, fun _ _ _ => rfl⟩
  · rw [← transition_proj h x]
    induction proj U x using Level.induction <;> simp_all
  · simp

variable (G) in
def mapAdd (ℓ : B →+ C) : Iwasawa B G →+ Iwasawa C G := (exists_mapAdd G ℓ).choose

@[simp] theorem coeff_proj_mapAdd (ℓ : B →+ C) (x : Iwasawa B G) (U : OpenSubgroup G) (g) :
    (proj U (mapAdd G ℓ x)).coeff g = ℓ ((proj U x).coeff g) := (exists_mapAdd G ℓ).choose_spec x U g


theorem proj_mapAdd (ℓ : B →+ C) (x : Iwasawa B G) (U : OpenSubgroup G) :
    proj U (mapAdd G ℓ x) = levelMapAdd ℓ U (proj U x) := by ext; simp [coeff_levelMapAdd]

theorem mapAdd_mapCoeff_mul (f : A →+* B) (ℓ : B →+ A) (hℓ : ∀ a b, ℓ (f a * b) = a * ℓ b) (x : Iwasawa A G)
    (y : Iwasawa B G) : mapAdd G ℓ (mapCoeff G f x * y) = x * mapAdd G ℓ y := ext fun U => by
  simp only [proj_mapAdd, map_mul, proj_mapCoeff]
  induction proj U x using Level.induction with
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | single g a =>
    induction proj U y using Level.induction with
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | single h b => simp [hℓ]

@[simp] theorem mapAdd_algebraMap (ℓ : B →+ C) (b : B) : mapAdd G ℓ (algebraMap B _ b) = algebraMap C _ (ℓ b) :=
  ext fun U => by simp [proj_mapAdd]

theorem push_mapAdd (φ : G →ₜ* H) (ℓ : B →+ C) (x : Iwasawa B G) :
    push C φ (mapAdd G ℓ x) = mapAdd H ℓ (push B φ x) := ext fun V => by
  obtain ⟨U, h⟩ := exists_level φ V
  simp only [proj_push φ U V h, proj_mapAdd]
  induction proj U x using Level.induction <;> simp_all

theorem eq_zero_of_forall_mapAdd (ℓ : ι → B →+ C) (hℓ : ∀ b, (∀ i, ℓ i b = 0) → b = 0) {x : Iwasawa B G}
    (h : ∀ i, mapAdd G (ℓ i) x = 0) : x = 0 :=
  ext_coeff fun U g => (hℓ _ fun i => by rw [← coeff_proj_mapAdd, h]; simp).trans (by simp)

end Iwasawa
end ArtinSoluble
