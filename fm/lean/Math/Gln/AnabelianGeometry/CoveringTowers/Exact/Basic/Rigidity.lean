import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Coordinates

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open IsLocalRing

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} (h : Φ.LiesOver ρ) (O : OpenSubgroup Φ.group)
  {I : Ideal (Iwasawa p (Layer Φ.kernel))} {ν : Iwasawa p (Layer Φ.kernel)}

include h

theorem exists_maximalIdeal_pow_le (hp : (p : Iwasawa p (Layer Φ.kernel)) ∈ I) (hν : ν ∈ I)
    (hpν : ¬(p : Iwasawa p (Layer Φ.kernel)) ∣ ν)
    (hI : ∀ e ∈ O, ∀ a ∈ I, Iwasawa.map p (layerAction Φ e) a ∈ I) :
    ∃ n : ℕ, maximalIdeal (Iwasawa p (Layer Φ.kernel)) ^ n ≤ I := by
  obtain ⟨b, hb⟩ := exists_layerEquiv h
  have := Tower.Profinite.finiteIndex_of_isOpen (U := O.toSubgroup) O.isOpen
  have hs : Iwasawa.IsVirtuallyStable b I :=
    .of_finiteIndex (ρ.comap Φ.proj Φ.proj_surjective) hb O.toSubgroup fun e he _ => hI e he
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun q ⟨hq, _⟩ => (eq_maximalIdeal ?_).ge
  exact hs.isMaximal_of_le (fun hle => hpν (Ideal.mem_span_singleton.1 (hle hν))) (hq hp) hq

theorem exists_maximalIdeal_pow_le_of_map_mem (hp : (p : Iwasawa p (Layer Φ.kernel)) ∈ I)
    (hpν : ¬(p : Iwasawa p (Layer Φ.kernel)) ∣ ν) (hI : ∀ e ∈ O, Iwasawa.map p (layerAction Φ e) ν ∈ I) :
    ∃ n : ℕ, maximalIdeal (Iwasawa p (Layer Φ.kernel)) ^ n ≤ I := by
  let I' := ⨅ e ∈ O, I.comap (Iwasawa.map p (layerAction Φ e))
  have hI' (a) : a ∈ I' ↔ ∀ e ∈ O, Iwasawa.map p (layerAction Φ e) a ∈ I := by
    simp only [I', Ideal.mem_iInf, Ideal.mem_comap]
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_le h O ((hI' _).2 fun e _ => by rwa [map_natCast])
    ((hI' _).2 hI) hpν fun e he a ha => (hI' _).2 fun e' he' => by
      rw [Iwasawa.map_map, ← layerAction_mul]
      exact (hI' a).1 ha _ (mul_mem he' he)
  exact ⟨n, fun a ha => by simpa [Iwasawa.map_id] using (hI' a).1 (hn ha) 1 (one_mem O)⟩

theorem exists_maximalIdeal_pow_le_span (hpν : ¬(p : Iwasawa p (Layer Φ.kernel)) ∣ ν) :
    ∃ (F : Finset Φ.group) (n : ℕ), (∀ e ∈ F, e ∈ O) ∧ maximalIdeal (Iwasawa p (Layer Φ.kernel)) ^ n ≤
      .span (insert (p : Iwasawa p (Layer Φ.kernel)) ((fun e => Iwasawa.map p (layerAction Φ e) ν) '' F)) := by
  classical
  obtain ⟨S, hS, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := Iwasawa p (Layer Φ.kernel))
    ((fun e => Iwasawa.map p (layerAction Φ e) ν) '' O)).1 (IsNoetherian.noetherian _)
  obtain ⟨F, hF, rfl⟩ := Finset.subset_set_image_iff.1 hS
  rw [Finset.coe_image] at hspan
  refine ⟨F, (exists_maximalIdeal_pow_le_of_map_mem h O (Ideal.subset_span (Set.mem_insert _ _)) hpν
    fun e he => ?_).imp fun _ hn => ⟨fun _ he => hF he, hn⟩⟩
  exact Ideal.span_mono (Set.subset_insert _ _) (hspan.le (Submodule.subset_span ⟨e, he, rfl⟩))

end MainClauses.AnabelianReciprocity.Tower.Exact
