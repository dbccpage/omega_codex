import Gln.ArtinConjecture.AllFields.Lifts.TwistRings.AbstractTwistRing
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.GaloisLifts.TwistRingValuations
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing
open Ideal hiding map_mul map_pow
variable {p : ℕ} [Fact p.Prime] {C C' R G : Type} [CommRing C] [CommRing C'] [CommRing R] [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G]
local notation "𝐏" => Iwasawa C G

scoped instance cnl [IsCNL C] [PComplete p C] : IsCNL 𝐏 := {}

omit [Fact p.Prime] in
include hG in
theorem mem_ext [IsNoetherianRing C] {I : Ideal C} {f : 𝐏} : f ∈ I.map (algebraMap C _) ↔ ∀ U g, (proj U f).coeff g ∈ I := by
  have := ker_mapCoeff (G := G) (Ideal.Quotient.mk I) (IsNoetherian.noetherian _)
  rw [mk_ker] at this
  simp only [← this, RingHom.mem_ker, ← Quotient.eq_zero_iff_mem (I := I), ← coeff_proj_mapCoeff]
  exact ⟨fun h => by simp [h], fun h => ext_coeff fun U g => by rw [h]; simp⟩

include hG in
theorem comap_ext [IsNoetherianRing C] [IsNoetherianRing C'] (ι : C →+* C') (I : Ideal C') :
    (I.map (algebraMap C' _)).comap (mapCoeff G ι) = (I.comap ι).map (algebraMap C _) := by
  ext f
  simp only [mem_comap, mem_ext, coeff_proj_mapCoeff]

theorem lin_ext {I : Ideal C} {f : 𝐏} (h : f ∈ I.map (algebraMap C _)) (ℓ : 𝐏 →ₗ[C] 𝐏) : ℓ f ∈ I.map (algebraMap C _) := by
  have := Submodule.smul_top_le_comap_smul_top I ℓ
  rw [smul_top_eq_map] at this
  exact this h

theorem prime_ext [IsMulTorsionFree G] [IsNoetherianRing C] {I : Ideal C} [I.IsPrime] (h : (p : C) ∈ I) : (I.map (algebraMap C 𝐏)).IsPrime := by
  have e := ker_mapCoeff (G := G) (Ideal.Quotient.mk I) (IsNoetherian.noetherian _)
  have : PComplete p (C ⧸ I) := .of_isNilpotent ⟨1, by simpa using Quotient.eq_zero_iff_mem.2 h⟩
  rw [mk_ker] at e
  exact e ▸ RingHom.ker_isPrime _

theorem unit_small [IsLocalRing R] {a : R} (h : a - 1 ∈ maximalIdeal R) : IsUnit a :=
  isUnit_of_mem_nonunits_one_sub_self a (by simpa using neg_mem h)

theorem mul_small {I : Ideal R} {a b : R} (h : a - 1 ∈ I) (k : b - 1 ∈ I) : a * b - 1 ∈ I := mem_eq (add_mem (mul_mem_right b _ h) k) (by ring)

variable [PComplete p C]

variable (p C) in
theorem charRes [IsLocalRing C] : CharP (ResidueField C) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast (residue C) p).symm.trans ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p C)))

scoped instance pComplete_residueField [IsLocalRing C] : PComplete p (ResidueField C) := have := charRes p C; inferInstance

omit [Fact p.Prime] in
include hG in
theorem of_small [IsLocalRing C] (g : G) : of C g - 1 ∈ maximalIdeal 𝐏 := fun h => by simpa using h.map (aug C G)

include hG in
theorem congr_of [IsLocalRing R] [IsNoetherianRing R] (hp : (p : R) ∈ maximalIdeal R) (ψ ψ' : 𝐏 →+* R) (J : Ideal R) (sm : ∀ g, ψ (of C g) - 1 ∈ maximalIdeal R)
    (hC : ∀ c, ψ (algebraMap C _ c) - ψ' (algebraMap C _ c) ∈ J) (h : ∀ g, ψ (of C g) - ψ' (of C g) ∈ J) (f) : ψ f - ψ' f ∈ J := by
  simp only [← Ideal.Quotient.eq (I := J)] at *
  nontriviality R ⧸ J
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := J))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := J))
  exact congr($(ringHom_ext' (p := p) (maximalIdeal (R ⧸ J)) (F := (Ideal.Quotient.mk J).comp ψ) (F' := (Ideal.Quotient.mk J).comp ψ')
    (map_nonunit (Ideal.Quotient.mk J) _ hp) (fun g => map_nonunit (Ideal.Quotient.mk J) _ (sm g)) hC h) f)

variable {η : G →ₜ* Multiplicative ℤ_[p]} {γ : G}

theorem congr_dir [IsLocalRing R] [IsNoetherianRing R] (hp : (p : R) ∈ maximalIdeal R) (hγ : η γ = .ofAdd 1) (ψ ψ' : 𝐏 →+* R) (J : Ideal R)
    (sm : ∀ g, ψ (of C g) - 1 ∈ maximalIdeal R) (sm' : ∀ g, ψ' (of C g) - 1 ∈ maximalIdeal R) (hC : ∀ c, ψ (algebraMap C _ c) = ψ' (algebraMap C _ c))
    (h : ∀ g, η g = 1 → ψ (of C g) - ψ' (of C g) ∈ J) (h' : ψ (of C γ) - ψ' (of C γ) ∈ J) (f) : ψ f - ψ' f ∈ J := by
  have su (z : ℤ_[p]) : ∃ g, (η g).toAdd = z := PadicInt.denseRange_natCast.induction_on z
    (isCompact_range (continuous_toAdd.comp η.continuous)).isClosed fun m => ⟨γ ^ m, by simp [hγ]⟩
  refine congr_of hp ψ ψ' J sm (by simp [hC]) (fun g => ?_) f
  rw [← Quotient.eq_zero_iff_mem]
  refine IsHausdorff.haus (I := maximalIdeal R) inferInstance _ fun n => SModEq.zero.2 ?_
  obtain ⟨z, hz⟩ := mem_span_singleton.1 (PadicInt.appr_spec n (η g).toAdd)
  generalize (η g).toAdd.appr n = m at hz
  obtain ⟨a, rfl⟩ := su z
  obtain ⟨k, hk, rfl⟩ : ∃ k, η k = 1 ∧ g = k * γ ^ m * a ^ p ^ n :=
    ⟨g / a ^ p ^ n / γ ^ m, Multiplicative.toAdd.injective (by simp [hγ]; linear_combination hz), by simp⟩
  convert Submodule.smul_mem_smul (n := Ideal.Quotient.mk J (ψ (of C (k * γ ^ m))))
    (sub_mem (pow_pow_sub_one_mem hp (sm a) n) (pow_pow_sub_one_mem hp (sm' a) n)) Submodule.mem_top using 1
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_sub, map_mul, map_pow, Ideal.Quotient.eq.2 h', Ideal.Quotient.eq.2 (h k hk)]
  ring

variable [IsCNL C]

variable (η γ) in
structure IsSub (b : 𝐏) (s : 𝐏 →ₐ[C] 𝐏) : Prop where
  dir : η γ = .ofAdd 1
  small : b - 1 ∈ maximalIdeal 𝐏
  fix : ∀ g, η g = 1 → s (of C g) = of C g
  val : s (of C γ) = b
  dvd : ∀ f, of C γ - b ∣ f - s f

theorem exists_sub (hγ : η γ = .ofAdd 1) {b : 𝐏} (hb : b - 1 ∈ maximalIdeal 𝐏) : ∃ s, IsSub η γ b s := by
  have hp := PComplete.mem_maximalIdeal p 𝐏
  obtain ⟨χ, sm, h⟩ := exists_char_padicInt _ hp (mul_small (of_small γ⁻¹) hb)
  have sm' (g) : ((univChar C G * χ.comp η.toMonoidHom) g : 𝐏) - 1 ∈ maximalIdeal 𝐏 := mul_small (of_small g) (sm _)
  let s : 𝐏 →ₐ[C] 𝐏 := ⟨eval (algebraMap C _) _ _ (.of_sub_one_mem hp sm'), eval_algebraMap _ _ _ _⟩
  have e (g) : s (of C g) = of C g * χ (η g) := eval_of ..
  clear_value s
  have v : s (of C γ) = b := by rw [e, hγ, h, ← mul_assoc, ← map_mul]; simp
  exact ⟨s, hγ, hb, fun g h => by simp [e, h], v, fun f => mem_span_singleton.1 <| congr_dir hp hγ (.id 𝐏) s.toRingHom _ of_small
    (fun g => mem_eq (sm' g) (by simp [e])) (by simp) (fun g h => by simp [e, h]) (by simp [v]) f⟩

namespace IsSub
variable {b b' : Iwasawa C G} {s s' : Iwasawa C G →ₐ[C] Iwasawa C G} (h : IsSub η γ b s)
include h

theorem mem {I : Ideal 𝐏} (m : of C γ - b ∈ I) {f} : s f ∈ I ↔ f ∈ I := by
  rw [← Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq.2 (I.mem_of_dvd (h.dvd f) m), Quotient.eq_zero_iff_mem]

theorem max {f} : s f ∈ maximalIdeal 𝐏 ↔ f ∈ maximalIdeal 𝐏 := h.mem (mem_eq (sub_mem (of_small γ) h.small) (by ring))

theorem one {f} (m : f - 1 ∈ maximalIdeal 𝐏) : s f - 1 ∈ maximalIdeal 𝐏 := mem_eq (h.max.2 m) (by simp)

theorem mem_sup (e : s b = b) {I : Ideal C} {f} : f ∈ span {of C γ - b} ⊔ I.map (algebraMap C _) ↔ s f ∈ I.map (algebraMap C _) :=
  ⟨fun m => let ⟨q, m⟩ := mem_span_singleton_sup_iff.1 m; by simpa [h.val, e] using lin_ext m s.toLinearMap,
    fun m => (h.mem (mem_sup_left (mem_span_singleton_self _))).1 (mem_sup_right m)⟩

theorem map [IsCNL C'] [PComplete p C'] (ι : C →+* C') {s'} (h' : IsSub η γ (mapCoeff G ι b) s') (f) : mapCoeff G ι (s f) = s' (mapCoeff G ι f) := by
  refine sub_eq_zero.1 (congr_dir (PComplete.mem_maximalIdeal p _) h.dir ((mapCoeff G ι).comp s.toRingHom) (s'.toRingHom.comp (mapCoeff G ι)) ⊥ (fun g => ?_)
    (fun g => mem_eq (h'.one (of_small g)) (by simp)) (by simp) (fun g e => by simp [h.fix g e, h'.fix g e]) (by simp [h.val, h'.val]) f)
  have := (h.mem (I := (maximalIdeal _).comap (mapCoeff G ι)) (mem_comap.2 (mem_eq (sub_mem (of_small γ) h'.small) (by simp))) (f := of C g - 1)).2
    (mem_comap.2 (mem_eq (of_small g) (by simp)))
  exact mem_eq (mem_comap.1 this) (by simp)

end IsSub

variable (p) in
structure IsCoord (K : Set G) (β : 𝐏) : Prop where
  mem : β ∈ maximalIdeal 𝐏
  dir : ∃ (η : G →ₜ* Multiplicative ℤ_[p]) (γ : G), η γ = .ofAdd 1 ∧ (∀ k ∈ K, η k = 1) ∧
    ∀ J : Ideal 𝐏, (∀ c ∈ maximalIdeal C, algebraMap C _ c ∈ J) → (∀ g, η g = 1 → of C g - 1 ∈ J) → β ∈ J → of C γ - 1 ∈ J

include hG in
theorem const_small {u : C} (h : u - 1 ∈ maximalIdeal C) : algebraMap C 𝐏 u - 1 ∈ maximalIdeal 𝐏 := mem_eq (map_nonunit (algebraMap C 𝐏) _ h) (by simp)

theorem isCoord_of {K : Set G} (hγ : η γ = .ofAdd 1) (hK : ∀ k ∈ K, η k = 1) {u : C} (h : u - 1 ∈ maximalIdeal C) : IsCoord p K (of C γ - algebraMap C _ u) :=
  ⟨mem_eq (sub_mem (of_small γ) (const_small h)) (by ring), η, γ, hγ, hK, fun _ a _ b => mem_eq (add_mem b (a _ h)) (by simp)⟩

namespace IsCoord
variable {K : Set G} {β : Iwasawa C G} (h : IsCoord p K β)
include h

theorem map [IsCNL C'] [PComplete p C'] (ι : C →+* C') [IsLocalHom ι] : IsCoord p K (mapCoeff G ι β) := by
  obtain ⟨η, γ, a, b, c⟩ := h.dir
  exact ⟨map_nonunit _ _ h.mem, η, γ, a, b, fun J x y z => by
    simpa using c (J.comap (mapCoeff G ι)) (fun c m => by simpa using x _ (map_nonunit ι c m)) (by simpa using y) z⟩

theorem primitive : IsPrimitive β := by
  obtain ⟨η, γ, a, -, c⟩ := h.dir
  let F := (mapCoeff _ (residue C)).comp (push C η).toRingHom
  have z : ∀ c ∈ maximalIdeal C, F (algebraMap C _ c) = 0 := fun c m => by simp [F, (residue_eq_zero_iff c).2 m]
  refine .of_map_ne_zero F z fun e => ?_
  have := c (RingHom.ker F) z (fun g e => by simp [F, e]) e
  have : of (ResidueField C) (η γ) = of _ 1 := by simpa [F, sub_eq_zero] using this
  simpa [a] using of_injective this

theorem sub {u : C} {s} (hs : IsSub η γ (algebraMap C _ u) s) (m : γ ∈ K) : IsCoord p K (s β) := by
  obtain ⟨η', γ', a, b, c⟩ := h.dir
  have : u - 1 ∈ maximalIdeal C := fun h => hs.small (by simpa only [map_sub, map_one] using h.map (algebraMap C 𝐏))
  exact ⟨hs.max.2 h.mem, η', γ', a, b, fun J x y z => c J x y ((hs.mem (mem_eq (sub_mem (y γ (b _ m)) (x _ this)) (by simp))).1 z)⟩

theorem solve : ∃ (η : G →ₜ* Multiplicative ℤ_[p]) (γ b s : _), IsSub η γ b s ∧ s β = 0 ∧ β ∣ of C γ - b ∧ ∀ k ∈ K, η k = 1 := by
  obtain ⟨η, γ, hγ, hK, c⟩ := h.dir
  have hp := PComplete.mem_maximalIdeal p 𝐏
  obtain ⟨s, hs⟩ := exists_sub (b := (1 : 𝐏)) hγ (by simp)
  let q := Ideal.Quotient.mk (span {β})
  have : Nontrivial (𝐏 ⧸ span {β}) := Quotient.nontrivial_iff.2 (mt span_singleton_eq_top.1 h.mem)
  have := isCNL_of_surjective_of_nontrivial q Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  let J := (maximalIdeal 𝐏).map (q.comp s.toRingHom)
  have mJ {f} (m : f ∈ maximalIdeal 𝐏) : s f ∈ J.comap q := mem_map_of_mem (q.comp s.toRingHom) m
  have : IsHausdorff J (𝐏 ⧸ span {β}) := .of_isLocalRing _ _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
    (map_le_iff_le_comap.2 fun f m => map_nonunit q _ (hs.max.2 m)))
  have k (g) (e : η g = 1) : of C g - 1 ∈ J.comap q := mem_eq (mJ (of_small g)) (by simp [hs.fix g e])
  obtain ⟨a, ha⟩ := surjective_of_mk_map_comp_surjective (I := maximalIdeal 𝐏) (q.comp s.toRingHom) (by
    rintro ⟨⟨f⟩⟩
    exact ⟨f, ((Ideal.Quotient.eq (I := J) (x := q f) (y := q (s f))).2 ((J.comap q).mem_of_dvd (hs.dvd f) (c _ (fun c m => s.commutes c ▸ mJ (map_nonunit _ c m)) k (by simp [q])))).symm⟩) (q (of C γ))
  obtain ⟨r, hr⟩ : β ∣ of C γ - s a := mem_span_singleton.1 (Ideal.Quotient.eq.1 ha.symm)
  obtain ⟨t, ht⟩ := exists_sub (b := s a) hγ (mem_eq (sub_mem (of_small γ) (mul_mem_right r _ h.mem)) (by rw [← hr]; ring))
  have e : t (s a) = s a := sub_eq_zero.1 (congr_dir hp hγ (t.comp s).toRingHom s.toRingHom ⊥ (fun g => ht.one (hs.one (of_small g))) (fun g => hs.one (of_small g))
    (by simp) (fun g e => by simp [hs.fix g e, ht.fix g e]) (by simp [hs.val]) a)
  let F := (mapCoeff _ (residue C)).comp (push C η).toRingHom
  have : IsLocalHom (push C η).toRingHom := ⟨(isLocalHom_push η).1⟩
  have Fs (f) (m : f ∈ maximalIdeal 𝐏) : F (s f) = 0 := by
    have := congr_dir (PComplete.mem_maximalIdeal p _) hγ (F.comp s.toRingHom) ((algebraMap _ _).comp ((residue C).comp (aug C G).toRingHom)) ⊥
      (fun g => mem_eq (map_nonunit F _ (hs.one (of_small g))) (by simp)) (by simp) (by simp [F]) (fun g e => by simp [F, hs.fix g e, e]) (by simp [hs.val]) f
    have z : residue C (aug C G f) = 0 := (residue_eq_zero_iff _).2 fun u => m (isUnit_of_map_unit (aug C G) _ u)
    simpa [z] using this
  have u : IsUnit r := by
    obtain ⟨v, hv⟩ := hs.dvd β
    have h₁ := congrArg F hr
    have h₂ := congrArg F hv
    have h₃ := Fs (a - 1) (hs.max.1 (mem_eq ht.small (by simp)))
    simp only [map_sub, map_mul, map_one, Fs β h.mem] at h₁ h₂ h₃
    refine isUnit_of_map_unit F _ (.of_mul_eq_one (F v) (mul_left_cancel₀ (a := F (of C γ) - 1) (fun e => ?_) (by linear_combination -h₁ - F r * h₂ - h₃)))
    have : of (ResidueField C) (η γ) = of _ 1 := by simpa [F, sub_eq_zero] using e
    simpa [hγ] using of_injective this
  exact ⟨η, γ, _, t, ht, (u.map t).mul_left_eq_zero.1 (by rw [← map_mul, ← hr, map_sub, ht.val, e, sub_self]), ⟨r, hr⟩, hK⟩

theorem see [IsCNL C'] [PComplete p C'] (ι : C →+* C') (m : mapCoeff G ι β ∈ maximalIdeal _) (I : Ideal C') {f q}
    (e : mapCoeff G ι f - mapCoeff G ι β * q ∈ I.map (algebraMap C' _)) : f ∈ span {β} ⊔ (I.comap ι).map (algebraMap C _) := by
  obtain ⟨η, γ, b, s, hs, z, d, -⟩ := h.solve
  obtain ⟨s', hs'⟩ := exists_sub (b := mapCoeff G ι b) hs.dir (mem_eq (sub_mem (of_small γ) (mem_of_dvd _ (map_dvd (mapCoeff G ι) d) m)) (by simp))
  refine (hs.mem (mem_sup_left (mem_span_singleton.2 d))).1 (mem_sup_right ?_)
  rw [← comap_ext]
  simpa [← hs.map ι hs', z] using lin_ext e s'.toLinearMap

end IsCoord
end ArtinAllFields.GaloisLifts.TwistRingValuations
