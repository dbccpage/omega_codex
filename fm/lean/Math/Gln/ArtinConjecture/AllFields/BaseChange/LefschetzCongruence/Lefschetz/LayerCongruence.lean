import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.LocalCohomology
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.TraceCongruence
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Congruence
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.LayerZeroTrace
namespace ArtinAllFields.Tr
open ArtinSoluble Iwasawa IsLocalRing

variable {p k j r D : ℕ} [Fact p.Prime] {κ κ' Λ R Γ₀ Γ₁ Γₙ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] [PComplete p (WittVector p κ)]
  [Field κ'] [CharP κ' p] [PerfectRing κ' p] [CommGroup Λ] [Group.FG Λ] {σ : MulAut Λ} [CommRing R] {φ : WittVector p κ' →+* R}
  [CommGroup Γ₀] [TopologicalSpace Γ₀] [IsFiniteZpModule p Γ₀] [CommGroup Γ₁] [TopologicalSpace Γ₁] [IsFiniteZpModule p Γ₁]
  [CommGroup Γₙ] [TopologicalSpace Γₙ] [IsFiniteZpModule p Γₙ]

namespace IwasawaLayers
variable {n : ℕ} {T : Tower p κ' n σ} [PComplete p (WittVector p κ')] [IsAdicComplete (maximalIdeal (WittVector p κ')) (WittVector p κ')]
  {ν : Λ →* Γ₀} {L : Set Γ₀} (hφ : IsTrunc φ p j)
include hφ

theorem layer {I} (h : T.IsLayer φ k ν L I) (i : ℕ) :
    Kills (van φ ν (I ⊔ augIdeal _ L)) (T.H φ k i) ∧ (DenseRange ν → IsArtinian (MonoidAlgebra R Λ) (T.H φ k i)) := by
  obtain ⟨E, d, hE, H⟩ := exists_same h hφ
  obtain ⟨-, s⟩ | ⟨-, s⟩ := H i
  · exact ⟨fun _ => ⟨0, fun _ _ => s.elim ..⟩, fun _ => inferInstance⟩
  · exact ⟨s.kills (map_surj hφ.surjective) (hE.kills hφ I _), fun d => s.artinian (hE.kills hφ I _) (ev_dense d _) (hE.artinian hφ I _)⟩

theorem layer_zero (ι : WittVector p κ →+* WittVector p κ') {I : Ideal _} (h : T.IsLayer φ 0 ν L (I.map (mapCoeff Γ₀ ι)))
    {u : Fin r → Γ₀} (hu : IsFreeFamily p u) (hL : augIdeal (WittVector p κ) L = augIdeal _ (Set.range u))
    (cm : IsCM (_ ⧸ I)) (dim : ringKrullDim (_ ⧸ I) = (D + r + 1 : ℕ)) (f : Fin D → _) (P : Fin D → _) (e : ∀ i, ev _ ν (P i) = mapCoeff Γ₀ ι (f i))
    (m : ∀ i, f i ∈ maximalIdeal _)
    (fin : maximalIdeal _ ≤ (I ⊔ augIdeal _ L ⊔ .span (Set.range f) ⊔ .span {(p : Iwasawa (WittVector p κ) Γ₀)}).radical) :
    ∃ (d : ℕ) (N : Type) (_ : AddCommGroup N) (_ : Module (MonoidAlgebra R Λ) N) (_ : Module R N) (_ : IsScalarTower R (MonoidAlgebra R Λ) N),
      (∀ i, i ≠ d → Subsingleton (T.H φ 0 i)) ∧ Coregular ((List.ofFn P).map (MonoidAlgebra.mapRingHom Λ φ)) (T.H φ 0 d) (.of _ N) ∧
      ∀ h x, ev _ ν h = mapCoeff Γ₀ ι x → LinearMap.trace R N (DistribSMul.toLinearMap R N (MonoidAlgebra.mapRingHom Λ φ h)) =
        φ (ι (Algebra.trace _ _ (Ideal.Quotient.mk (I ⊔ augIdeal _ L ⊔ .span (Set.range f)) x))) := by
  have irr := WittVector.irreducible p (k := κ)
  have ne : I ≠ ⊤ := by rintro rfl; rw [ringKrullDim_eq_bot_of_subsingleton] at dim; exact WithBot.bot_ne_natCast _ dim
  let l := List.ofFn (fun i => of (WittVector p κ) (u i) - 1) ++ List.ofFn f
  have el : Ideal.ofList l = augIdeal _ L ⊔ .span (Set.range f) := by rw [Ideal.ofList_append, ofList_aug, ofList_ofFn, hL]
  have ml : Ideal.ofList l ≤ maximalIdeal _ := el.le.trans (sup_le (augIdeal_le.2 fun g _ => of_mem_max g) (Ideal.span_le.2 (Set.range_subset_iff.2 m)))
  have mp := PComplete.mem_maximalIdeal p (Iwasawa (WittVector p κ) Γ₀)
  have m1 : Ideal.ofList ((p : Iwasawa (WittVector p κ) Γ₀) ^ j :: l) ≤ maximalIdeal _ := by
    rw [Ideal.ofList_cons]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ mp _ hφ.pos)) ml
  have s1 : Seq I (p ^ j :: l) := seq_of_cm cm ne (dim.trans (congrArg _ (by simp [l, add_comm]))) m1
    (by rw [Ideal.ofList_cons, sup_comm _ (Ideal.ofList l), el, ← sup_assoc, ← sup_assoc]; exact rad_pow fin j)
  have s2 : Seq I (l ++ [(p : Iwasawa (WittVector p κ) Γ₀)]) := seq_of_cm cm ne (dim.trans (congrArg _ (by simp [l]; omega)))
    (by rw [Ideal.ofList_append, Ideal.ofList_singleton]; exact sup_le ml ((Ideal.span_singleton_le_iff_mem _).2 mp))
    (by rwa [Ideal.ofList_append, Ideal.ofList_singleton, el, ← sup_assoc, ← sup_assoc])
  have := exists_trace ι irr hφ ν (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (sup_le (le_maximalIdeal ne) ml)) (seq_append.1 s2).2.1
  rw [el, ← sup_assoc] at this
  obtain ⟨N, a, b, c, t, same, tr⟩ := this fin
  obtain ⟨E, d, hE, H⟩ := exists_same h hφ
  have eP : (List.ofFn f).map (mapCoeff Γ₀ ι) = (List.ofFn P).map (ev _ ν) := by simp [Function.comp_def, e]
  have eI : (I ⊔ augIdeal _ L ⊔ .span (Set.range f)).map (mapCoeff Γ₀ ι) =
      I.map (mapCoeff Γ₀ ι) ⊔ augIdeal _ L ⊔ .ofList ((List.ofFn P).map (ev _ ν)) := by
    rw [Ideal.map_sup, Ideal.map_sup, map_aug, ← ofList_ofFn, Ideal.map_ofList, eP]
  have fin' := map_rad ι irr hφ (rad_pow fin j)
  rw [Ideal.map_sup, eI, Ideal.map_span, Set.image_singleton, map_pow, map_natCast] at fin'
  obtain ⟨d', z, co⟩ := hE.coregular hφ (I.map (mapCoeff Γ₀ ι)) hu (by rw [← map_aug ι, hL, map_aug]) ((List.ofFn P).map (ev _ ν))
    (by simpa [l, Function.comp_def, e] using s1.regular ι irr hφ ne m1) fin'
  rw [eI] at same
  refine ⟨d' + d, N, a, b, c, t, fun i ne => (H i).elim (·.2) fun ⟨le, e, _⟩ => e.subsingleton_congr.2 (z _ (by omega)), ?_, tr⟩
  exact ((H _).resolve_left fun h => by have := h.1; omega).2.coregular same (map_surj hφ.surjective) (by rwa [Nat.add_sub_cancel])
end IwasawaLayers

open IwasawaLayers MvPolynomial in
theorem Tower.traceCongr (H : TraceCongruence p κ') (hp : p ≠ 2) (ι : κ →+* κ') (T : Tower p κ' (2 * k + 1) σ) (hφ : IsTrunc φ p j)
    (hj : k * (p * 2 ^ (D * p)) ≤ j) (ν : Λ →* Γₙ) (dense : DenseRange ν) (ν₀ : Γₙ →* Γ₀) (ν₁ : Γₙ →* Γ₁) {g : Γₙ → Γₙ}
    (hg : ∀ t, g (ν t) = ν (σ t)) {L₀ : Set Γ₀} {L₁ : Set Γ₁} {Lₙ : Set Γₙ} {T₀ : Ideal (Iwasawa (WittVector p κ) Γ₀)}
    {T₁ : Ideal (Iwasawa (WittVector p κ) Γ₁)} {Tₙ : Ideal (Iwasawa (WittVector p κ) Γₙ)}
    (h₀ : T.IsLayer φ 0 (ν₀ ∘ ν) L₀ (T₀.map (mapCoeff Γ₀ (WittVector.map ι))))
    (h₁ : T.IsLayer φ 1 (ν₁ ∘ ν) L₁ (T₁.map (mapCoeff Γ₁ (WittVector.map ι))))
    (hₙ : T.IsLayer φ (2 * k + 1) ν Lₙ (Tₙ.map (mapCoeff Γₙ (WittVector.map ι))))
    {u : Fin r → Γ₀} (hu : IsFreeFamily p u) (hL : augIdeal (WittVector p κ) L₀ = augIdeal _ (Set.range u))
    (cm : IsCM (_ ⧸ T₀)) (dim : ringKrullDim (_ ⧸ T₀) = (D + r + 1 : ℕ)) :
    BaseChange₃.TraceCongr k D ν₀ ν₁ g (T₀ ⊔ augIdeal _ L₀) (T₁ ⊔ augIdeal _ L₁) (Tₙ ⊔ augIdeal _ Lₙ) := by
  have irr := WittVector.irreducible p (k := κ)
  have : PComplete p (WittVector p κ') := ⟨inferInstance⟩
  have : IsAdicComplete (maximalIdeal (WittVector p κ')) (WittVector p κ') := hφ.irreducible.maximalIdeal_eq ▸ this.out
  generalize WittVector.map (p := p) ι = w at h₀ h₁ hₙ
  obtain ⟨_, gen, fin⟩ := Group.fg_iff.1 ‹Group.FG Λ›
  obtain ⟨s, t, -, rfl⟩ := fin.fin_param
  refine ⟨s, fun i => ν (t i), by rw [Set.range_comp', ← MonoidHom.map_closure, gen, ← MonoidHom.range_eq_map]; exact dense, fun f f1 top bot => ?_⟩
  let P (t : Fin s → Λ) : MvPolynomial (Fin s) (WittVector p κ) →+* MonoidAlgebra (WittVector p κ') Λ :=
    eval₂Hom (MonoidAlgebra.singleOneRingHom.comp w) fun i => .single (t i) 1
  have eP {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] (ν : Λ →* Γ) (t) : ∀ h, ev _ ν (P t h) = mapCoeff Γ w (aeval (fun i => of _ (ν (t i))) h) :=
    RingHom.congr_fun (f := (ev _ ν).comp (P t)) (g := (mapCoeff Γ w).comp (aeval fun i => of _ (ν (t i))).toRingHom)
      (MvPolynomial.ringHom_ext (by simp [P]) (by simp [P]))
  have eσ (τ : Λ →* Λ) : (MonoidAlgebra.mapRingHom Λ φ).comp (P fun i => τ (t i)) =
      (MonoidAlgebra.mapDomainRingHom R τ).comp ((MonoidAlgebra.mapRingHom Λ φ).comp (P t)) := MvPolynomial.ringHom_ext (by simp [P]) (by simp [P])
  clear_value P
  rw [sup_right_comm] at bot
  obtain ⟨d, N, _, _, _, _, zero, co, tr⟩ := layer_zero (ν := ν₀.comp ν) hφ w h₀ hu hL cm dim _ (fun i => P t (f i)) (fun i => eP _ t (f i))
    (fun i => by
      rw [maximalIdeal_eq, mem_adicIdeal, comp_aeval_apply]
      simp only [aug_of]; exact bot_le (a := maximalIdeal (WittVector p κ)) (f1 i)) bot
  set l := (List.ofFn fun i => P t (f i)).map (MonoidAlgebra.mapRingHom Λ φ)
  have it (n : ℕ) (x) : g^[n] (ν x) = ν ((σ ^ n) x) := by induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, hg, ih]; rfl
  obtain ⟨𝔞, fin, cut⟩ := IwasawaLayers.exists_cut (φ := φ) dense (I := Tₙ.map (mapCoeff Γₙ w) ⊔ augIdeal _ Lₙ)
    (K := .span {x | ∃ i : ℕ, ∃ y ∈ l, x = MonoidAlgebra.mapDomainRingHom R (σ ^ i).toMonoidHom y}) (by
      rw [sup_right_comm] at top
      refine (map_rad w irr hφ (rad_pow top j)).trans (Ideal.radical_mono ?_)
      rw [sup_assoc, Ideal.map_sup, Ideal.map_sup, map_aug, ← Ideal.span_union]
      refine sup_le_sup_left (Ideal.map_le_of_le_comap (Ideal.span_le.2 ?_)) _
      rintro _ (⟨⟨n, i⟩, rfl⟩ | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_comap]
      · simp only [it, ← eP]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 (Ideal.subset_span ⟨n, _, List.mem_map_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩),
          RingHom.congr_fun (eσ (σ ^ n).toMonoidHom) (f i)⟩))
      · rw [map_pow, map_natCast, ← map_natCast (ev _ ν), ← map_pow]
        exact Ideal.mem_map_of_mem _ (by rw [Ideal.mem_comap, map_pow, map_natCast, IwasawaLayers.pow_eq_zero hφ]; exact zero_mem _))
  obtain ⟨m, K⟩ := T.cut_congr H hp hφ l (by simpa [l] using hj) (van_anti _) (van_anti _) (fun i => (IwasawaLayers.layer hφ hₙ i).2 dense)
    (fun i => (IwasawaLayers.layer hφ hₙ i).1) fin cut (fun i => (IwasawaLayers.layer (ν := ν₁.comp ν) hφ h₁ i).1) zero co
  refine ⟨fun j => aeval (fun i => of _ (ν₀ (ν (t i)))) (f j), m, by simp, fun h hh => dvd_of_dvd w irr hφ
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.Prime.pos Fact.out) (Nat.two_pow_pos _))).trans hj) ?_⟩
  replace hh := Ideal.mem_map_of_mem (mapCoeff Γ₁ w) hh
  rw [Ideal.map_sup, Ideal.map_sup, map_aug, Ideal.map_pow, map_max w irr hφ] at hh
  have := K _ (Ideal.mem_map_of_mem _ (x := P t h) (by rw [Ideal.mem_comap, eP]; exact hh))
  rwa [tr _ _ (eP ..), Nat.mul_div_cancel_left _ two_pos] at this

end ArtinAllFields.Tr
