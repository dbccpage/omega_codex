import Gln.ArtinConjecture.AllFields.Monodromy.RiemannSums
noncomputable section
namespace ArtinAllFields
open ArtinSoluble Iwasawa IsLocalRing PointAux
variable {p : ℕ} {O R R' R'' Γ Δ Θ : Type} [CommRing O] [CommRing R] [CommRing R'] [CommRing R''] [CommGroup Γ] [TopologicalSpace Γ]
  [CommGroup Δ] [TopologicalSpace Δ] [CommGroup Θ] [TopologicalSpace Θ]

theorem complete_of_le {I J : Ideal R} (h : IsAdicComplete J R) (hI : I.FG) (le : I ≤ J.radical) : IsAdicComplete I R :=
  Adic.isAdicComplete_of_le_radical le hI
theorem complete_of_nilpotent {I : Ideal R} (h : IsNilpotent I) : IsAdicComplete I R :=
  h.elim fun _ e => CA.isAdicComplete_of_pow_le (I := ⊥) (a := 1) (by simp) e.le
theorem complete_of_finite [IsNoetherianRing R] {I : Ideal R} (h : IsAdicComplete I R) {g : R →+* R'} (hg : g.Finite) :
    IsAdicComplete (I.map g) R' := by
  algebraize [g]
  exact (IsAdicComplete.map_algebraMap_iff (S := R') I R').2 (CA.isAdicComplete_of_finite I)
theorem padicIntHom_unique [Fact p.Prime] [PComplete p R] (f : ℤ_[p] →+* R) : f = padicIntHom p R := RingHom.ext fun a => eq_of_forall_map_eq_mod_pow p fun n B _ q hq => by
  have (z : ℤ_[p] →+* R) : q (z a) = a.appr n := by
    simpa using dvd_sub_iff.1 (Ideal.mem_span_singleton.1 (a.appr_spec n)) B (q.comp z) hq
  rw [this, this]
@[simp] theorem map_padicIntHom₂ [Fact p.Prime] [PComplete p R] [PComplete p R'] (g : R →+* R') (a : ℤ_[p]) : g (padicIntHom p R a) = padicIntHom p R' a :=
  RingHom.congr_fun (padicIntHom_unique (g.comp _)) a

namespace Pt
variable (x : Pt O Γ R) (g : R →+* R') (φ : Δ →ₜ* Γ)
theorem coe_chr (a : Γ) : (x.chr a : R) = x (of O a) := rfl
theorem map_apply (a) : x.map g a = g (x a) := rfl
theorem pull_apply (a) : x.pull φ a = x (push O φ a) := rfl
@[simp] theorem univ_map : (univ O Γ).map x = x := rfl
@[simp] theorem map_id : x.map (.id R) = x := rfl
theorem map_map (g' : R' →+* R'') : (x.map g).map g' = x.map (g'.comp g) := rfl
theorem map_pull : (x.map g).pull φ = (x.pull φ).map g := rfl
theorem pull_pull (ψ : Θ →ₜ* Δ) : (x.pull φ).pull ψ = x.pull (φ.comp ψ) := RingHom.ext fun _ => congrArg x (push_push ..)
@[simp] theorem pull_id : x.pull (.id Γ) = x := RingHom.ext fun _ => congrArg x (push_id _)
@[simp] theorem chr_pull (a : Δ) : (x.pull φ).chr a = x.chr (φ a) := Units.ext (congrArg x (push_of ..))
@[simp] theorem coe_chr_map (a : Γ) : ((x.map g).chr a : R') = g (x.chr a) := rfl
theorem centre_pull [IsLocalRing R] : (x.pull φ).centre = x.centre.comap (push O φ) := rfl
theorem centre_map_le [IsLocalRing R] [IsLocalRing R'] : (x.map g).centre ≤ x.centre := fun _ h hu => h (hu.map g)
theorem centre_map [IsLocalRing R] [IsLocalRing R'] [IsLocalHom g] : (x.map g).centre = x.centre :=
  (x.centre_map_le g).antisymm fun _ h hu => h (isUnit_of_map_unit g _ hu)
theorem augIdeal_le_ker {s : Set Γ} : augIdeal O s ≤ RingHom.ker x ↔ ∀ a ∈ s, x.chr a = 1 := by
  simp [augIdeal, Ideal.span_le, Set.subset_def, sub_eq_zero, Units.ext_iff, coe_chr]
theorem map_augIdeal (s : Set Γ) : (augIdeal O s).map x = Ideal.span ((fun a => (x.chr a : R) - 1) '' s) := by
  simp [augIdeal, Ideal.map_span, Set.image_image, coe_chr]

variable [Fact p.Prime] [PComplete p O] [IsFiniteZpModule p Γ] [IsFiniteZpModule p Δ] [IsFiniteZpModule p Θ]
theorem zp_pull_comm : (x.pull φ).zp = x.zp.pull φ := RingHom.ext fun _ => congrArg x (push_mapCoeff ..)
theorem padicIntPoint_map : (x.map g).zp = x.zp.map g := rfl
@[simp] theorem character_padicIntPoint : x.zp.chr = x.chr := MonoidHom.ext fun _ => Units.ext (congrArg x (mapCoeff_of ..))
@[simp] theorem zp_eq_self_of_padicInt (x : Pt ℤ_[p] Γ R) : x.zp = x := RingHom.ext fun μ => by
  rw [zp, ← padicIntHom_unique (.id _)]; simp

theorem pull_sub_mem {p : ℕ} [IsFiniteZpModule p Γ] [PComplete p O] {φ ψ : Δ →ₜ* Γ} {J : Ideal R} (h : ∀ a, (x.chr (φ a) : R) - x.chr (ψ a) ∈ J) (μ) :
    x.pull φ μ - x.pull ψ μ ∈ J := by
  have le : augIdeal O (Set.range fun a => (ψ a)⁻¹ * φ a) ≤ J.comap x := augIdeal_le.2 (by
    rintro _ ⟨a, rfl⟩
    rw [Ideal.mem_comap, map_sub, ← coe_chr]
    simpa [mul_sub] using J.mul_mem_left (x.chr (ψ a))⁻¹.1 (h a))
  rw [pull_apply, pull_apply, ← map_sub]
  refine le (mem_augIdeal_iff.2 fun V hV => ?_)
  obtain ⟨U, h1, h2⟩ : ∃ U : OpenSubgroup Δ, (∀ g ∈ U, φ g ∈ V) ∧ ∀ g ∈ U, ψ g ∈ V :=
    (exists_level φ V).elim fun U h => (exists_level ψ V).elim fun U' h' => ⟨U ⊓ U', fun g k => h g k.1, fun g k => h' g k.2⟩
  rw [map_sub, sub_eq_zero, proj_push φ U V h1, proj_push ψ U V h2]
  induction proj U μ using Level.induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a => rw [levelMap_single, levelMap_single, (QuotientGroup.eq (s := V.toSubgroup)).2 (hV ⟨g, rfl⟩)]
theorem pull_congr {p : ℕ} [IsFiniteZpModule p Γ] [PComplete p O] {φ ψ : Δ →ₜ* Γ} (h : ∀ a, x.chr (φ a) = x.chr (ψ a)) : x.pull φ = x.pull ψ :=
  RingHom.ext fun μ => sub_eq_zero.1 (x.pull_sub_mem (J := ⊥) (by simp [h]) μ)
theorem exists_eq_pull {p : ℕ} [IsFiniteZpModule p Γ] [IsFiniteZpModule p Δ] [PComplete p O]
    {π : Γ →ₜ* Δ} (hπ : Function.Surjective π) (h : ∀ a, π a = 1 → x.chr a = 1) : ∃ y : Pt O Δ R, x = y.pull π :=
  ⟨_, ((push O π).toRingHom.liftOfRightInverse_comp _ (Function.rightInverse_surjInv (push_surjective (A := O) hπ))
    ⟨x, (ker_push (A := O) π).le.trans (x.augIdeal_le_ker.2 h)⟩).symm⟩

theorem ext_of_sub_mem [IsCoef p O] {x y : Pt O Γ R} (J : Ideal R) [IsHausdorff J R] (hp : (p : R) ∈ J) (h : ∀ μ, x μ - y μ ∈ J)
    (hc : x.chr = y.chr) : x = y :=
  exists_ext_sub_mem J hp h fun S e => mem_subring S fun a => e _ (by rw [← coe_chr, hc, coe_chr])

def Small (p : ℕ) {G : Type} (η : G → Rˣ) : Prop := ∃ J : Ideal R, IsAdicComplete J R ∧ (p : R) ∈ J ∧ ∀ a, (η a : R) - 1 ∈ J

variable (ι : O →+* R) {η η' : Γ →* Rˣ}
theorem complete_span (J : Ideal R) [IsAdicComplete J R] (hp : (p : R) ∈ J.radical) (h : ∀ a, (x.chr a : R) - 1 ∈ J.radical) :
    IsAdicComplete (Ideal.span (insert (p : R) (Set.range fun g => (x.chr g : R) - 1))) R := by
  refine complete_of_le ‹_› ?_ (Ideal.span_le.2 (Set.insert_subset hp (Set.range_subset_iff.2 h)))
  rw [Ideal.span_insert, ← Set.image_univ, ← map_augIdeal]
  exact Submodule.FG.sup (Submodule.fg_span_singleton _) ((augIdeal_fg _).map x)
theorem Small.of_pt (J : Ideal R) [IsAdicComplete J R] (hp : (p : R) ∈ J.radical) (h : ∀ a, (x.chr a : R) - 1 ∈ J.radical) : Small p x.chr :=
  ⟨_, x.complete_span J hp h, Ideal.subset_span (.inl rfl), fun g => Ideal.subset_span (.inr ⟨g, rfl⟩)⟩
theorem Small.pComplete {G : Type} {η : G → Rˣ} (h : Small p η) : PComplete p R := h.elim fun J ⟨_, hp, _⟩ => .of_mem J hp
theorem Small.comp {G G' : Type} {η : G → Rˣ} (h : Small p η) (f : G' → G) : Small p fun a => η (f a) :=
  h.imp fun _ k => ⟨k.1, k.2.1, fun _ => k.2.2 _⟩
theorem Small.left (h : Small p (η.coprod η')) : Small p η := by simpa using h.comp (·, 1)
theorem Small.right (h : Small p (η.coprod η')) : Small p η' := by simpa using h.comp (1, ·)
theorem Small.mul (h : Small p (η.coprod η')) : Small p (η * η' : Γ →* Rˣ) := h.comp fun a => (a, a)
theorem Small.complete (h : Small p η) : IsAdicComplete (Ideal.span (insert (p : R) (Set.range fun g => (η g : R) - 1))) R := by
  have := h.pComplete
  obtain ⟨J, _, hp, h⟩ := h
  obtain ⟨y, rfl⟩ : ∃ y : Pt R Γ R, y.chr = η := ⟨eval (.id R) J η (.of_sub_one_mem hp h), by ext; simp [coe_chr]⟩
  exact y.complete_span J (Ideal.le_radical hp) fun a => Ideal.le_radical (h a)
omit [PComplete p O] in
theorem ofChr_of (h : Small p η) (a : Γ) : ofChr ι η (of O a) = η a := by rw [ofChr, dif_pos h.complete]; simp
theorem ofChr_eq_eval (J : Ideal R) [IsAdicComplete J R] (hp : (p : R) ∈ J) (h : AdicCont J η) : ofChr ι η = eval ι J η h := by
  have e : chr (eval ι J η h) = η := by ext; simp [coe_chr]
  have s := Small.of_pt (eval ι J η h) J (Ideal.le_radical hp) (by rw [e]; exact h.sub_one_mem_radical hp)
  rw [e] at s
  rw [ofChr, dif_pos s.complete]
  exact (ringHom_ext J (show AdicCont J (chr (eval ι J η h)) by rwa [e]) (by simp) (by simp)).symm
theorem Small.of_radical [IsNoetherianRing R] (J : Ideal R) [IsAdicComplete J R] (hp : (p : R) ∈ J.radical) (h : ∀ a, (η a : R) - 1 ∈ J.radical) :
    Small p η := ⟨J.radical, complete_of_le ‹_› (IsNoetherian.noetherian _) le_rfl, hp, h⟩
theorem chr_ofChr (h : Small p η) : (ofChr ι η).chr = η := MonoidHom.ext fun a => Units.ext (ofChr_of ι h a)
omit [PComplete p O] in
@[simp] theorem ofChr_algebraMap (a : O) : ofChr ι η (algebraMap O _ a) = ι a := by
  rw [ofChr]; split_ifs <;> simp
theorem ofChr_eq (h : Small p η) {y : Pt O Γ R} (hA : ∀ a, y (algebraMap O _ a) = ι a) (hG : ∀ a, y (of O a) = η a) : y = ofChr ι η := by
  obtain ⟨J, _, hp, k⟩ := id h
  exact ringHom_ext' J hp (by simpa [hG]) (by simpa) (by simpa [ofChr_of ι h])
omit [PComplete p O] in
@[simp] theorem ofChr_one (μ) : ofChr ι (1 : Γ →* Rˣ) μ = ι (aug O Γ μ) := by
  rw [ofChr]; split_ifs
  exacts [eval_one .., rfl]
omit [PComplete p O] in
theorem ofChr_of_not_small (h : ¬ Small p η) (μ) : ofChr ι η μ = ι (aug O Γ μ) := by
  rw [ofChr, dif_neg fun k => h ⟨_, k, Ideal.subset_span (.inl rfl), fun g => Ideal.subset_span (.inr ⟨g, rfl⟩)⟩]; rfl
theorem ofChr_mapCoeff (j : R' →+* R) (f : R'' →+* R') (μ) : ofChr j η (mapCoeff Γ f μ) = ofChr (j.comp f) η μ := by
  rw [ofChr, ofChr]; split_ifs <;> simp [eval_mapCoeff]
theorem ofChr_chr (h : Small p x.chr) : ofChr (x.comp (algebraMap O _)) x.chr = x :=
  (ofChr_eq (x.comp (algebraMap O _)) h (y := x) (fun _ => rfl) fun _ => rfl).symm
theorem ofChr_pull (h : Small p η) : (ofChr ι η).pull φ = ofChr ι (η.comp φ.toMonoidHom) :=
  ofChr_eq ι (η := η.comp φ.toMonoidHom) (h.comp φ) (by simp [pull_apply]) (by simp [pull_apply, ofChr_of ι h])
theorem ofChr_map (h : Small p η) (h' : Small p ((Units.map g.toMonoidHom).comp η)) :
    (ofChr ι η).map g = ofChr (g.comp ι) ((Units.map g.toMonoidHom).comp η) :=
  ofChr_eq _ h' (by simp [map_apply]) (by simp [map_apply, ofChr_of ι h])
theorem ofCharacter_padicIntPoint [PComplete p R] : (ofChr ι η).zp = ofChr (padicIntHom p R) η := by
  rw [← padicIntHom_unique (ι.comp (padicIntHom p O))]; exact RingHom.ext (ofChr_mapCoeff _ _)

theorem germ_apply (μ) : x.germ Δ μ = mapCoeff Δ x (prodEquiv O Γ Δ μ) := rfl
@[simp] theorem germ_algebraMap (a : O) : x.germ Δ (algebraMap O _ a) = algebraMap R _ (x (algebraMap O _ a)) := by
  rw [germ_apply, AlgEquiv.commutes, Iwasawa.algebraMap_apply (A := Iwasawa O Γ), mapCoeff_algebraMap]
@[simp] theorem taylor_algebraMap (a : O) : x.taylor (algebraMap O _ a) = algebraMap R _ (x (algebraMap O _ a)) := by
  simp [taylor, pull_apply]
include p in
theorem ext₂ {y z : Pt O Θ (Iwasawa (Iwasawa O Γ) Δ)} (h : ∀ a, aug _ _ (aug _ _ (y (of O a))) = 1)
    (hA : ∀ a, y (algebraMap O _ a) = z (algebraMap O _ a)) (hG : ∀ a, y (of O a) = z (of O a)) : y = z :=
  have := isAdicComplete Δ (pIdeal p O Γ) natCast_mem_pIdeal
  ringHom_ext' (adicIdeal Δ (pIdeal p O Γ)) (natCast_mem_adicIdeal Δ natCast_mem_pIdeal) (by simp [mem_adicIdeal, h]) hA hG

theorem germ_of (a : Γ × Δ) : x.germ Δ (of O a) = algebraMap R _ (x.chr a.1 : R) * of R a.2 := by simp [germ_apply, coe_chr]
@[simp] theorem germ_fst : (x.germ Δ).fst = x.map (algebraMap R _) := RingHom.ext fun μ => by
  simp [pull_apply, germ_apply, prodEquiv_push_inl, map_apply]
theorem germ_map : (x.map g).germ Δ = (x.germ Δ).map (mapCoeff Δ g) := RingHom.ext fun _ => (mapCoeff_mapCoeff ..).symm
theorem germ_pull : (x.pull φ).germ Θ = (x.germ Θ).pull (φ.prodMap (.id Θ)) := by
  rw [← x.univ_map, map_pull, germ_map, germ_map, map_pull]
  refine congrArg (map · _) (ext₂ ?_ ?_ ?_) <;> simp [germ_of, pull_apply, coe_chr, univ]
theorem germ_push (ψ : Δ →ₜ* Θ) : (x.germ Δ).map (push R ψ).toRingHom = (x.germ Θ).pull (.prodMap (.id Γ) ψ) := by
  have : ((univ O Γ).germ Δ).map (push _ ψ).toRingHom = ((univ O Γ).germ Θ).pull (.prodMap (.id Γ) ψ) := by
    refine ext₂ ?_ ?_ ?_ <;> simp [germ_of, pull_apply, map_apply, coe_chr, univ]
  rw [← x.univ_map, germ_map, germ_map, map_pull, ← this]
  exact RingHom.ext fun _ => push_mapCoeff ..
theorem germ_aug : (x.germ Δ).map (aug R Δ).toRingHom = x.pull (.fst Γ Δ) := by
  have : (univ O Γ).pull (.fst Γ Δ) = ((univ O Γ).germ Δ).map (aug _ Δ).toRingHom := by
    refine ringHom_ext' (pIdeal p O Γ) natCast_mem_pIdeal ?_ ?_ ?_ <;> simp [germ_of, pull_apply, map_apply, coe_chr, univ, mem_adicIdeal]
  rw [← x.univ_map, germ_map, map_pull, this]
  exact RingHom.ext fun _ => aug_mapCoeff ..
theorem germ_pull_prod : (x.germ Δ).pull (φ.prod (.id Δ)) = (x.pull φ).taylor := by
  rw [taylor, germ_pull, pull_pull]; rfl
theorem taylor_of (a : Γ) : x.taylor (of O a) = algebraMap R _ (x.chr a : R) * of R a := by simp [taylor, pull_apply, germ_of]
@[simp] theorem aug_taylor (μ) : aug R Γ (x.taylor μ) = x μ := by
  have : x.taylor.map (aug R Γ).toRingHom = x := by rw [taylor, ← map_pull, germ_aug, pull_pull]; exact x.pull_id
  exact RingHom.congr_fun this μ
theorem taylor_map : (x.map g).taylor = x.taylor.map (mapCoeff Γ g) := by rw [taylor, germ_map]; rfl
theorem taylor_pull : x.taylor.pull φ = (x.pull φ).taylor.map (push R φ).toRingHom := by
  rw [← germ_pull_prod, ← map_pull, germ_push, taylor, pull_pull, pull_pull]; rfl
theorem taylor_apply (μ) : x.taylor μ = mapCoeff Γ x ((univ O Γ).taylor μ) := RingHom.congr_fun ((univ O Γ).taylor_map x) μ
theorem taylor_mapCoeff [PComplete p R'] (f : R' →+* O) (μ) : x.taylor (mapCoeff Γ f μ) = taylor (x.comp (mapCoeff Γ f)) μ := by
  simp only [taylor, pull_apply, germ_apply]
  rw [push_mapCoeff, prodEquiv_mapCoeff, mapCoeff_mapCoeff]
theorem taylor_taylor [PComplete p R] (y : Pt R Γ R') (μ) : y.taylor (x.taylor μ) = (x.taylor.map y).taylor μ := by
  have e : (univ O Γ).taylor.taylor = (univ O Γ).taylor.map (univ _ Γ).taylor := by
    have h := natCast_mem_adicIdeal Γ (natCast_mem_pIdeal (p := p) (A := O) (G := Γ))
    have := isAdicComplete Γ (pIdeal p O Γ) natCast_mem_pIdeal
    have := isAdicComplete Γ _ h
    refine ringHom_ext' _ (natCast_mem_adicIdeal Γ h) ?_ ?_ ?_ <;> simp [mem_adicIdeal, taylor_of, coe_chr, map_apply, univ, mul_assoc]
  rw [x.taylor_apply, taylor_mapCoeff, taylor_apply, taylor_map, map_apply]
  conv_rhs => rw [← x.univ_map, taylor_map, taylor_map, e, map_apply, map_apply, mapCoeff_mapCoeff]

theorem twist_apply (μ) : x.twist η μ = ofChr (.id R) η (x.taylor μ) := rfl

theorem chr_twist (h : Small p η) : (x.twist η).chr = x.chr * η := by
  ext a; simp [coe_chr, twist_apply, taylor_of, ofChr_of _ h]
@[simp] theorem twist_one : x.twist 1 = x := RingHom.ext fun μ => by simp [twist_apply]
@[simp] theorem twist_algebraMap (a : O) : x.twist η (algebraMap O _ a) = x (algebraMap O _ a) := by
  simp [twist_apply]
theorem twist_of_not_small (h : ¬ Small p η) : x.twist η = x := RingHom.ext fun μ => by simp [twist_apply, ofChr_of_not_small _ h]
theorem twist_sub_mem {J : Ideal R} (h : ∀ a, (η a : R) - 1 ∈ J) (μ) : x.twist η μ - x μ ∈ J := by
  by_cases s : Small p η
  · have := s.pComplete
    have le : RingHom.ker (aug R Γ) ≤ J.comap (ofChr (.id R) η) := by rw [ker_aug, augIdeal_le]; simpa [ofChr_of _ s]
    simpa [twist_apply] using @le (x.taylor μ - algebraMap R _ (x μ)) (by simp)
  · simp [x.twist_of_not_small s]
theorem twist_pull (h : Small p η) : (x.twist η).pull φ = (x.pull φ).twist (η.comp φ.toMonoidHom) := by
  have := h.pComplete
  rw [twist, twist, map_pull, taylor_pull, ← ofChr_pull φ _ h]; rfl
theorem twist_map (h : Small p η) (h' : Small p ((Units.map g.toMonoidHom).comp η)) :
    (x.twist η).map g = (x.map g).twist ((Units.map g.toMonoidHom).comp η) := RingHom.ext fun μ => by
  have := h.pComplete
  rw [twist_apply, taylor_map, map_apply x.taylor, ofChr_mapCoeff]
  exact RingHom.congr_fun (ofChr_map g (.id R) h h') _
theorem ofChr_twist (h : Small p (η.coprod η')) : (ofChr ι η).twist η' = ofChr ι (η * η') :=
  ofChr_eq ι h.mul (by simp) fun a => by rw [← coe_chr, chr_twist _ h.right, chr_ofChr _ h.left]
theorem twist_twist (h : Small p (η.coprod η')) : (x.twist η).twist η' = x.twist (η * η') := RingHom.ext fun μ => by
  have := h.pComplete
  rw [twist_apply, twist_apply, ← ofChr_twist _ h, twist_apply, taylor_taylor]; rfl
theorem centre_twist [IsLocalRing R] : (x.twist η).centre = x.centre := by
  by_cases s : Small p η
  · obtain ⟨J, _, -, h⟩ := s
    ext μ
    have := (jacobson_eq_maximalIdeal ⊥ bot_ne_top).le (IsAdicComplete.le_jacobson_bot J (x.twist_sub_mem h μ))
    simp only [Ideal.mem_comap]
    rw [← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq.2 this, Ideal.Quotient.eq_zero_iff_mem]
  · rw [x.twist_of_not_small s]
end Pt

section
variable [Fact p.Prime] [IsFiniteZpModule p Γ] [IsFiniteZpModule p Δ] [PComplete p R] [PComplete p R'] (μ ν : Iwasawa R Γ) {f f' : Γ → ℤ_[p]}

theorem pow_dvd_moment_sub_sum (hf : Continuous f) (n : ℕ) (U : OpenSubgroup Γ) (c : Γ ⧸ U.toSubgroup → ℤ) (h : ∀ g : Γ, (p : ℤ_[p]) ^ n ∣ f g - c g) :
    (p : R) ^ n ∣ measureIntegral μ f - (proj U μ).coeff.sum fun g a => a * c g := spec hf μ n U c h
theorem map_moment (hf : Continuous f) (g : R →+* R') : g (measureIntegral μ f) = measureIntegral (mapCoeff Γ g μ) f := eq_of_forall_map_eq_mod_pow p fun n B _ q hq => by
  obtain ⟨U, c, h⟩ := (eventually_exists_approximatesModPow hf n).exists
  rw [← q.comp_apply g, h.map_measureIntegral_eq_riemannSum hf _ hq, h.map_measureIntegral_eq_riemannSum hf _ hq, proj_mapCoeff]
  induction proj U μ using Level.induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a => simp
theorem moment_push (hf : Continuous f) (φ : Δ →ₜ* Γ) (μ : Iwasawa R Δ) : measureIntegral (push R φ μ) f = measureIntegral μ (f ∘ φ) := eq_of_forall_map_eq_mod_pow p fun n B _ q hq => by
  obtain ⟨V, c, h⟩ := (eventually_exists_approximatesModPow hf n).exists
  obtain ⟨U, hU⟩ := exists_level φ V
  have h' : ApproximatesModPow (f ∘ φ) n U (c ∘ QuotientGroup.map U.toSubgroup V.toSubgroup φ.toMonoidHom hU) := fun g => h (φ g)
  rw [h.map_measureIntegral_eq_riemannSum hf _ hq, h'.map_measureIntegral_eq_riemannSum (hf.comp (map_continuous φ)) _ hq, proj_push φ U V hU]
  induction proj U μ using Level.induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a => rw [levelMap_single, riemannSum_single, riemannSum_single]; rfl
theorem measureIntegral_of (hf : Continuous f) (a : Γ) : measureIntegral (of R a) f = padicIntHom p R (f a) := eq_of_forall_map_eq_mod_pow p fun n B _ q hq => by
  obtain ⟨U, c, h⟩ := (eventually_exists_approximatesModPow hf n).exists
  simp [h.map_measureIntegral_eq_riemannSum hf q hq, h.val _ q hq]
theorem moment_add_left (hf : Continuous f) : measureIntegral (μ + ν) f = measureIntegral μ f + measureIntegral ν f := eq_of_forall_map_eq_mod_pow p fun n B _ q hq => by
  obtain ⟨U, c, h⟩ := (eventually_exists_approximatesModPow hf n).exists
  simp [h.map_measureIntegral_eq_riemannSum hf q hq]
theorem moment_zero_left (hf : Continuous f) : measureIntegral (0 : Iwasawa R Γ) f = 0 := by simpa using moment_add_left (0 : Iwasawa R Γ) 0 hf
theorem moment_smul_left (hf : Continuous f) (r : R) : measureIntegral (r • μ) f = r * measureIntegral μ f := eq_of_forall_map_eq_mod_pow p fun n B _ q hq => by
  obtain ⟨U, c, h⟩ := (eventually_exists_approximatesModPow hf n).exists
  simp only [map_mul, h.map_measureIntegral_eq_riemannSum hf q hq, map_smul]
  induction proj U μ using Level.induction with
  | add x y hx hy => simp only [map_add, smul_add, mul_add, hx, hy]
  | single g a => simp [mul_assoc]
theorem moment_add_right (hf : Continuous f) (hf' : Continuous f') : measureIntegral μ (f + f') = measureIntegral μ f + measureIntegral μ f' := eq_of_forall_map_eq_mod_pow p fun n B _ q hq => by
  obtain ⟨U, ⟨c, h⟩, ⟨c', h'⟩, d, k⟩ := ((eventually_exists_approximatesModPow hf n).and ((eventually_exists_approximatesModPow hf' n).and (eventually_exists_approximatesModPow (f := f + f') (hf.add hf') n))).exists
  rw [map_add, h.map_measureIntegral_eq_riemannSum hf q hq, h'.map_measureIntegral_eq_riemannSum hf' q hq, k.map_measureIntegral_eq_riemannSum (hf.add hf') q hq]
  induction proj U μ using Level.induction with
  | add x y hx hy => simp only [map_add, hx, hy]; ring
  | single g a => simp [← h.val (padicIntHom p R) q hq, ← h'.val (padicIntHom p R) q hq, ← k.val (padicIntHom p R) q hq, mul_add]
theorem moment_smul_right (hf : Continuous f) (c : ℤ_[p]) : measureIntegral μ (c • f) = padicIntHom p R c * measureIntegral μ f := eq_of_forall_map_eq_mod_pow p fun n B _ q hq => by
  have hc : Continuous (c • f) := hf.const_smul c
  obtain ⟨U, ⟨e, h⟩, d, k⟩ := ((eventually_exists_approximatesModPow hf n).and (eventually_exists_approximatesModPow hc n)).exists
  rw [map_mul, h.map_measureIntegral_eq_riemannSum hf q hq, k.map_measureIntegral_eq_riemannSum hc q hq]
  induction proj U μ using Level.induction with
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  | single g a => simp [← h.val (padicIntHom p R) q hq, ← k.val (padicIntHom p R) q hq, mul_left_comm]
@[simp] theorem measureIntegral_one : measureIntegral μ (1 : Γ → ℤ_[p]) = aug R Γ μ := eq_of_forall_map_eq_mod_pow p fun n B _ q hq => by
  have U : OpenSubgroup Γ := ⊤
  have h : ApproximatesModPow (1 : Γ → ℤ_[p]) n U 1 := by simp [ApproximatesModPow]
  rw [h.map_measureIntegral_eq_riemannSum continuous_const q hq, aug_eq U]
  induction proj U μ using Level.induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a => rw [evalLevel_single]; simp
theorem dvd_moment_sub (hf : Continuous f) (hf' : Continuous f') {c : ℤ_[p]} (h : ∀ a, c ∣ f a - f' a) : padicIntHom p R c ∣ measureIntegral μ f - measureIntegral μ f' := by
  refine padicIntHom_dvd_of_pow_dvd fun n hn => ?_
  obtain ⟨U, d, k⟩ := (eventually_exists_approximatesModPow hf' n).exists
  simpa using dvd_sub (spec hf μ n U d fun g => by simpa using dvd_add (hn.trans (h g)) (k g)) (spec hf' μ n U d k)
theorem dvd_moment_mul_sub_sum {ι : Type} [Fintype ι] {u v : ι → Γ → ℤ_[p]} (hf : Continuous f) (hu : ∀ i, Continuous (u i)) (hv : ∀ i, Continuous (v i))
    {c : ℤ_[p]} (h : ∀ a b, c ∣ f (a * b) - ∑ i, u i a * v i b) : padicIntHom p R c ∣ measureIntegral (μ * ν) f - ∑ i, measureIntegral μ (u i) * measureIntegral ν (v i) := by
  refine padicIntHom_dvd_of_pow_dvd fun n hn => dvd_sub_iff.2 fun B _ q hq => ?_
  obtain ⟨U, ⟨d, k⟩, H⟩ := ((eventually_exists_approximatesModPow hf n).and (Filter.eventually_all.2 fun i => (eventually_exists_approximatesModPow (hu i) n).and (eventually_exists_approximatesModPow (hv i) n))).exists
  choose cu ku using fun i => (H i).1
  choose cv kv using fun i => (H i).2
  simp only [map_sum, map_mul, k.map_measureIntegral_eq_riemannSum hf q hq, fun i => (ku i).map_measureIntegral_eq_riemannSum (hu i) q hq, fun i => (kv i).map_measureIntegral_eq_riemannSum (hv i) q hq]
  induction proj U μ using Level.induction with
  | add x y hx hy => simp only [map_add, add_mul, Finset.sum_add_distrib, hx, hy]
  | single g a =>
    induction proj U ν using Level.induction with
    | add x y hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy]
    | single g' b =>
      have := dvd_sub_iff.1 (hn.trans (h g g')) B (q.comp (padicIntHom p R)) hq
      simp only [RingHom.comp_apply, map_sum, map_mul, k.val _ q hq, fun i => (ku i).val (padicIntHom p R) q hq,
        fun i => (kv i).val (padicIntHom p R) q hq, QuotientGroup.mk_mul] at this
      simp only [MonoidAlgebra.single_mul_single, riemannSum_single, map_mul, map_intCast, this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
theorem moment_taylor_dirac (hf : Continuous f) (r : R) (a : Γ) :
    measureIntegral ((Pt.univ R Γ).taylor (algebraMap R _ r * of R a)) f = algebraMap R _ (r * padicIntHom p R (f a)) * of R a := by
  rw [map_mul, Pt.taylor_of, Pt.taylor_algebraMap, ← mul_assoc, ← map_mul, ← Algebra.smul_def, moment_smul_left _ hf, measureIntegral_of hf]
  simp [Pt.coe_chr, Pt.univ, mul_right_comm]
theorem moment_taylor_mem (hf : Continuous f) {n U c} (h : ApproximatesModPow f n U c) (hμ : μ ∈ Ideal.span {(p : Iwasawa R Γ) ^ n} ⊔ augIdeal R (U : Set Γ)) :
    measureIntegral ((Pt.univ R Γ).taylor μ) f ∈ Ideal.span {(p : Iwasawa R Γ) ^ n} ⊔ augIdeal R (U : Set Γ) := by
  have key (B : Type) [CommRing B] (x : Pt R Γ B) (hq : (p : B) ^ n = 0) (hx : ∀ a ∈ U, x (of R a) = 1) :
      x (measureIntegral ((Pt.univ R Γ).taylor μ) f) = 0 := by
    have : PComplete p B := .of_isNilpotent ⟨n, hq⟩
    have e : proj U (x.taylor μ) = 0 := (sup_le (c := RingHom.ker ((proj U).toRingHom.comp x.taylor))
      ((Ideal.span_singleton_le_iff_mem _).2 (by
        rw [RingHom.mem_ker, map_pow, map_natCast, ← map_natCast (algebraMap B (Level B U)), ← map_pow, hq, map_zero]))
      (augIdeal_le.2 fun a ha => by
        simp [Pt.taylor_of, Pt.coe_chr, hx a ha, (QuotientGroup.eq_one_iff (N := U.toSubgroup) a).2 ha, ← MonoidAlgebra.one_def])) hμ
    rw [map_moment _ hf, ← Pt.taylor_apply]
    simpa [e] using h.map_measureIntegral_eq_riemannSum hf (.id B) hq (x.taylor μ)
  exact Ideal.Quotient.eq_zero_iff_mem.1 (key _ (Ideal.Quotient.mk _) (quot_pow (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
    fun a ha => Ideal.Quotient.eq.2 (Ideal.mem_sup_right (of_sub_one_mem_augIdeal ha)))
theorem moment_moment_taylor₂ (hf : Continuous f) (hf' : Continuous f') (x : Pt R Γ R') :
    measureIntegral (x.taylor (measureIntegral ((Pt.univ R Γ).taylor μ) f)) f' = measureIntegral (x.taylor μ) (f * f') := by
  have hm : Continuous (f * f') := hf.mul hf'
  rw [x.taylor_apply, x.taylor_apply, ← map_moment _ hf', ← map_moment _ hm]
  refine congrArg x (sub_eq_zero.1 (Adic.eq_zero (pIdeal p R Γ) fun n => ?_))
  obtain ⟨E, hE⟩ : ∃ E : Iwasawa R Γ →+ Iwasawa R Γ, ∀ μ,
      E μ = measureIntegral ((Pt.univ R Γ).taylor (measureIntegral ((Pt.univ R Γ).taylor μ) f)) f' - measureIntegral ((Pt.univ R Γ).taylor μ) (f * f') :=
    ⟨.mk' _ fun a b => by simp only [map_add, moment_add_left _ _ hf, moment_add_left _ _ hf', moment_add_left _ _ hm]; exact add_sub_add_comm .., fun _ => rfl⟩
  obtain ⟨V, hV⟩ := adicCont_univChar Γ _ (Ideal.mem_span_singleton_self (p : R)) n
  obtain ⟨U, le, ⟨c, h⟩, ⟨c', h'⟩, d, k⟩ := ((Filter.eventually_le_atBot V).and ((eventually_exists_approximatesModPow hf n).and ((eventually_exists_approximatesModPow hf' n).and (eventually_exists_approximatesModPow hm n)))).exists
  obtain ⟨ν, e, z⟩ : ∃ ν, proj U ν = proj U μ ∧ E ν = 0 := by
    induction proj U μ using Level.induction with
    | add x y hx hy => exact hx.elim fun a ha => hy.elim fun b hb => ⟨a + b, by simp [ha, hb]⟩
    | single g a =>
      refine ⟨algebraMap R _ a * of R g, by simp, ?_⟩
      rw [hE, moment_taylor_dirac hf, moment_taylor_dirac hf', moment_taylor_dirac hm]; simp [mul_assoc]
  have m : μ - ν ∈ Ideal.span {(p : Iwasawa R Γ) ^ n} ⊔ augIdeal R (U : Set Γ) := Ideal.mem_sup_right (by rw [← ker_proj]; simp [e])
  rw [← hE, show E μ = E (μ - ν) by simp [z], hE]
  exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_pow natCast_mem_pIdeal n)) (augIdeal_le.2 fun a ha => hV a (le ha))
    (sub_mem (moment_taylor_mem _ hf' h' (moment_taylor_mem _ hf h m)) (moment_taylor_mem _ hm k m))
theorem ofChr_eq_sum_moment {ι : Type} [Fintype ι] {u : ι → Γ → ℤ_[p]} (hu : ∀ i, Continuous (u i)) {η : Γ →* Rˣ} (hη : Pt.Small p η) {s : ι → R}
    (h : ∀ a, (η a : R) = ∑ i, s i * padicIntHom p R (u i a)) : Pt.ofChr (.id R) η μ = ∑ i, s i * measureIntegral μ (u i) := by
  obtain ⟨J, _, hp, k⟩ := hη
  have hc := AdicCont.of_sub_one_mem hp k
  rw [Pt.ofChr_eq_eval _ J hp hc]
  refine eq_of_forall_mk_eq J fun n => ?_
  obtain ⟨V, hV⟩ := hc n
  obtain ⟨U, le, H⟩ := ((Filter.eventually_le_atBot V).and (Filter.eventually_all.2 fun i => eventually_exists_approximatesModPow (hu i) n)).exists
  choose c H using H
  have hq := quot_pow (Ideal.pow_mem_pow hp n)
  have hU : ∀ g ∈ U, (η g : R) - 1 ∈ J ^ n := fun g h => hV g (le h)
  rw [mk_eval _ _ _ _ n U hU]
  simp only [map_sum, map_mul, fun i => (H i).map_measureIntegral_eq_riemannSum (hu i) (Ideal.Quotient.mk _) hq]
  induction proj U μ using Level.induction with
  | add x y hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy]
  | single g a => simp [h, fun i => (H i).val (padicIntHom p R) (Ideal.Quotient.mk _) hq, Finset.mul_sum, mul_left_comm]
end
end ArtinAllFields
