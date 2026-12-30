import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentDimension
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem finrank_hodgeTateSpace_conj {m : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ ρ' : PadicHodge.LRep p m} (γ : PadicHodge.Γ p) (i : ℤ)
    (h : ∀ δ ∈ H', γ⁻¹ * δ * γ ∈ H ∧ ρ' δ = ρ (γ⁻¹ * δ * γ)) (h' : ∀ δ ∈ H, γ * δ * γ⁻¹ ∈ H') :
    Module.finrank (PadicHodge.Qp p) (PadicHodge.HodgeTateSpace H ρ γ i) = Module.finrank (PadicHodge.Qp p) (PadicHodge.HodgeTateSpace H' ρ' 1 i) := by
  have a := LarsenPink.rank_le (H := H) (H' := H') (ρ := ρ) (ρ' := ρ') γ γ 1 i (one_mul γ) h h'
  have b := LarsenPink.rank_le (H := H') (H' := H) (ρ := ρ') (ρ' := ρ) γ⁻¹ 1 γ i (by simp)
    (fun δ hδ => ⟨by simpa using h' δ hδ, by
      have := (h _ (h' δ hδ)).2
      simpa [mul_assoc] using this.symm⟩)
    (fun δ hδ => by simpa using (h δ hδ).1)
  unfold Module.finrank
  rw [le_antisymm a b]

theorem hodgeTate_eq_map_hodge (C : Const p) (w : ℕ) (𝒦 : PField p) (k : DworkFamily.St.Fld) (P : Ideal DworkFamily.St.Zb)
    (j : DworkFamily.St.Qb →+* PadicAlgCl p) (pres : Presents 𝒦 k P j) (σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p))
    (hc : IsCrys 𝒦 (hodge C w) (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ))) (M : Multiset ℤ) (j' : DworkFamily.St.Qb →+* PadicAlgCl p)
    (hj' : PadicHodge.Ind j' P) (hM : PadicHodge.HasHT (PadicHodge.localGaloisComap j' k P) (PadicHodge.localPullbackRep j' σ) 1 M) :
    ∃ δ : PadicAbsoluteGaloisGroup₂ p, M = Finset.univ.val.map (hodge C w δ) := by
  have hP : P.IsMaximal := pres.1.2.1
  have hj : PadicHodge.Ind j P := pres.2.1
  obtain ⟨δ, hδ⟩ := LarsenPink.exists_gal hP hj hj'
  refine ⟨δ, Multiset.ext.2 fun i => ?_⟩
  have e1 := hM i
  have e2 := hc.2 δ i
  rw [e1, e2, ← pres.2.2]
  change _ = Module.finrank (PadicHodge.Qp p) (PadicHodge.HodgeTateSpace (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ) δ i)
  symm
  refine finrank_hodgeTateSpace_conj δ i (fun g hg => ?_) (fun g hg => ?_)
  · have r := LarsenPink.res_conj hδ g
    refine ⟨?_, ?_⟩
    · show PadicHodge.res j _ ∈ AutomorphyLiftingStatement.loc k P
      rw [← r]; exact hg
    · change AutomorphyLiftingStatement.gen σ (PadicHodge.res j' g) = AutomorphyLiftingStatement.gen σ (PadicHodge.res j _)
      rw [r]
  · have r := LarsenPink.res_conj hδ (δ * g * δ⁻¹)
    show PadicHodge.res j' _ ∈ AutomorphyLiftingStatement.loc k P
    rw [r]
    have : δ⁻¹ * (δ * g * δ⁻¹) * δ = g := by group
    rw [this]; exact hg

theorem strictMono_hodge (C : Const p) (w : ℕ) (δ : PadicAbsoluteGaloisGroup₂ p) : StrictMono (hodge C w δ) := by
  intro a b hab
  have hb : ¬ (b = 0) := fun h => by simp [h] at hab
  have hk : (0 : ℤ) < C.κ := by exact_mod_cast C.κ_pos
  have hab' : (a.val : ℤ) < b.val := by exact_mod_cast hab
  simp only [hodge, Const.h, hb, false_and, if_false, sub_zero]
  split_ifs <;> nlinarith

theorem card_filter_pairs_lt (n : ℕ) :
    ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun x => x.1 < x.2).card = n * (n - 1) / 2 := by
  have e1 : ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun x => x.1 < x.2).card =
      ∑ a : Fin n, (Finset.Ioi a).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext b; simp
  rw [e1]
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, ← Finset.sum_range_id n]
  exact Finset.sum_range_reflect (fun i => i) n

theorem inv_map_of_strictMono {n : ℕ} (f : Fin n → ℤ) (hf : StrictMono f) :
    PerfectRingCohomology.inv (Finset.univ.val.map f) = n * (n - 1) / 2 := by
  unfold PerfectRingCohomology.inv
  rw [PolarisedDeformation.th3.prod_map, Multiset.filter_map, Multiset.card_map, ← card_filter_pairs_lt n, Finset.card_def,
    Finset.filter_val, Finset.product_val]
  congr 1
  refine Multiset.filter_congr fun x _ => ?_
  simp [hf.lt_iff_lt]

theorem apply_mem_of_presents {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}
    (pres : Presents 𝒦 k P j) (a : k) : j a ∈ 𝒦 := by
  have hj : PadicHodge.Ind j P := pres.2.1
  rw [← InfiniteGalois.fixedField_fixingSubgroup 𝒦]
  rintro ⟨g, hg⟩
  have hg' : g ∈ PadicHodge.localGaloisComap j k P := by
    have : g ∈ DworkFamily.St.localGaloisSubgroup j k P := by rw [pres.2.2]; exact hg
    exact this
  have hr := (LarsenPink.mem_localGaloisSubgroup_iff hj).1 hg'
  change g (j a) = j a
  rw [← PadicHodge.res_spec]
  exact congrArg j (hr ⟨a.1, a.2⟩)

theorem eq_adjoin_range_of_presents {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}
    (pres : Presents 𝒦 k P j) : 𝒦 = IntermediateField.adjoin ℚ_[p] (Set.range fun a : k => j a) := by
  have hj : PadicHodge.Ind j P := pres.2.1
  set L := IntermediateField.adjoin ℚ_[p] (Set.range fun a : k => j a)
  apply le_antisymm
  · have hfix : L.fixingSubgroup ≤ 𝒦.fixingSubgroup := by
      intro g hg
      rw [← pres.2.2]
      change g ∈ PadicHodge.localGaloisComap j k P
      rw [LarsenPink.mem_localGaloisSubgroup_iff hj]
      rintro ⟨a, ha⟩
      have h1 : g (j a) = j a := hg ⟨j a, IntermediateField.subset_adjoin _ _ ⟨⟨a, ha⟩, rfl⟩⟩
      apply j.injective
      change j (PadicHodge.res j g a) = j a
      rw [PadicHodge.res_spec, h1]
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    rintro ⟨g, hg⟩
    rw [← InfiniteGalois.fixedField_fixingSubgroup 𝒦] at hx
    exact hx ⟨g, hfix hg⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact apply_mem_of_presents pres a

def RestrictedEmbedding {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}
    (pres : Presents 𝒦 k P j) (φ : 𝒦 →ₐ[ℚ_[p]] PadicAlgCl p) : k →+* AutomorphyLiftingStatement.Ql p :=
  φ.toRingHom.comp ((j.comp k.val.toRingHom).codRestrict 𝒦.toSubring fun a => apply_mem_of_presents pres a)

theorem restrictedEmbedding_apply {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}
    (pres : Presents 𝒦 k P j) (φ : 𝒦 →ₐ[ℚ_[p]] PadicAlgCl p) (a : k) :
    RestrictedEmbedding pres φ a = φ ⟨j a, apply_mem_of_presents pres a⟩ := rfl

theorem restrictedEmbedding_mem {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}
    (pres : Presents 𝒦 k P j) (φ : 𝒦 →ₐ[ℚ_[p]] PadicAlgCl p) : RestrictedEmbedding pres φ ∈ PerfectRingCohomology.Emb p k P := by
  have hj : PadicHodge.Ind j P := pres.2.1
  let δ : PadicHodge.Γ p := AlgEquiv.ofBijective (φ.liftNormal (PadicAlgCl p)) (AlgHom.normal_bijective _ _ _ _)
  refine ⟨(δ : PadicAlgCl p →+* PadicAlgCl p).comp j, LarsenPink.Ind.gal hj δ, fun a => ?_⟩
  rw [restrictedEmbedding_apply]
  exact φ.liftNormal_commutes (PadicAlgCl p) ⟨j a, apply_mem_of_presents pres a⟩

theorem restrictedEmbedding_inj {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}
    (pres : Presents 𝒦 k P j) : Function.Injective (RestrictedEmbedding pres) := by
  intro φ ψ h
  refine IntermediateField.algHom_ext_of_eq_adjoin ℚ_[p] (eq_adjoin_range_of_presents pres) ?_
  rintro _ ⟨a, rfl⟩
  have := congrArg (fun f : k →+* AutomorphyLiftingStatement.Ql p => f a) h
  simpa only [restrictedEmbedding_apply] using this

theorem finite_embeddings_inducing_prime (k : DworkFamily.St.Fld) [FiniteDimensional ℚ k] (P : Ideal DworkFamily.St.Zb) :
    (PerfectRingCohomology.Emb p k P).Finite := by
  have : Finite (k →+* AutomorphyLiftingStatement.Ql p) :=
    Finite.of_injective (fun τ : k →+* AutomorphyLiftingStatement.Ql p => τ.toRatAlgHom) fun a b h => by
      ext x; exact congrArg (fun f : k →ₐ[ℚ] AutomorphyLiftingStatement.Ql p => f x) h
  exact Set.toFinite _

theorem finrank_le_ncard_embeddings {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb}
    {j : DworkFamily.St.Qb →+* PadicAlgCl p} (pres : Presents 𝒦 k P j) :
    Module.finrank ℚ_[p] 𝒦 ≤ (PerfectRingCohomology.Emb p k P).ncard := by
  have : FiniteDimensional ℚ k := pres.1.1
  rw [← AlgHom.card ℚ_[p] 𝒦 (PadicAlgCl p), ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard_of_injOn (RestrictedEmbedding pres) (fun φ _ => restrictedEmbedding_mem pres φ)
    ((restrictedEmbedding_inj pres).injOn) (finite_embeddings_inducing_prime k P)

theorem hodgeTateSpace_congr {m : ℕ} {H : Subgroup (PadicHodge.Γ p)} {ρ ρ' : PadicHodge.LRep p m} (e : ∀ g ∈ H, ρ' g = ρ g)
    (γ : PadicHodge.Γ p) (i : ℤ) : PadicHodge.HodgeTateSpace H ρ' γ i = PadicHodge.HodgeTateSpace H ρ γ i := by
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun g hg => by rw [← e g hg]; exact h1 g hg, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun g hg => by rw [e g hg]; exact h1 g hg, h2⟩

theorem isRepL_congr₂ {m : ℕ} {H : Subgroup (PadicHodge.Γ p)} {ρ ρ' : PadicHodge.LRep p m} (e : ∀ g ∈ H, ρ' g = ρ g)
    (h : PadicHodge.IsRepL H ρ) : PadicHodge.IsRepL H ρ' :=
  ⟨h.1, fun a ha b hb => by rw [e _ (H.mul_mem ha hb), e a ha, e b hb]; exact h.2.1 a ha b hb,
    h.2.2.congr fun g hg => by rw [e g hg]⟩

theorem isCrystalline_congr {m : ℕ} {𝒦 : PField p} {μ : PadicAbsoluteGaloisGroup₂ p → Fin m → ℤ} {V V' : PadicHodge.LRep p m}
    (hV : IsCrys 𝒦 μ V) (e : ∀ g ∈ 𝒦.fixingSubgroup, V' g = V g) : IsCrys 𝒦 μ V' := by
  obtain ⟨⟨hr, W, hW⟩, hT⟩ := hV
  refine ⟨⟨isRepL_congr₂ e hr, W, fun g hg => ?_⟩, fun γ i => ?_⟩
  · have := hW g hg
    unfold PadicHodge.act at this ⊢
    rw [e g hg]; exact this
  · rw [hT γ i, hodgeTateSpace_congr e]

theorem integral_of_residually_trivial_lift {n : ℕ} {𝒦 : PField p} {V : PadicHodge.LRep p (n + 1)}
    (hL : IsLiftQ fun s : 𝒦.fixingSubgroup => (V s).val) : PadicHodge.IsIntegralRepOn 𝒦.fixingSubgroup V := by
  intro g hg i l
  have h1 := hL.res ⟨g, hg⟩ i l
  have e : (V g).val i l = ((V g).val - 1) i l + (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl p)) i l := by
    simp
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le ?_)
  by_cases hil : i = l <;> simp [Matrix.one_apply, hil]

theorem componentDimension_rank : ST.hodgeTateNumbersEqWeights (p := p) := by
  intro C w 𝒦 k P j h fd pres dict V hV hL
  have hj : PadicHodge.Ind j P := pres.2.1
  have hk : FiniteDimensional ℚ k := pres.1.1
  have hH : 𝒦.fixingSubgroup = PadicHodge.localGaloisComap j k P := pres.2.2.symm
  obtain ⟨σ, hσ⟩ := (PadicHodge.trans p).push C.N P j 𝒦.fixingSubgroup V hj hV.1.1 (integral_of_residually_trivial_lift hL)
  have hc : IsCrys 𝒦 (hodge C w) (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ)) := isCrystalline_congr hV hσ
  have hrep : AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ := by
    refine ((PadicHodge.trans p).rep C.N P j k σ hj hk).2 ?_
    rw [← hH]
    exact isRepL_congr₂ hσ hV.1.1
  have hS := (dict σ hrep).2 hc
  have key : ∀ τ ∈ PerfectRingCohomology.Emb p k P, PerfectRingCohomology.inv (h (PerfectRingCohomology.ext k P τ)) = C.N * (C.N - 1) / 2 := by
    intro τ hτ
    have hx : LocalLiftingRing.Induces (PerfectRingCohomology.ext k P τ) P ∧ ∀ a : k, PerfectRingCohomology.ext k P τ a = τ a := Classical.epsilon_spec hτ
    obtain ⟨δ, hδ⟩ := hodgeTate_eq_map_hodge C w 𝒦 k P j pres σ hc _ _ hx.1 (hS.1.2 _ hx.1).2
    rw [hδ]
    exact inv_map_of_strictMono _ (strictMono_hodge C w δ)
  have hfin := finite_embeddings_inducing_prime (p := p) k P
  unfold PerfectRingCohomology.dm
  rw [finsum_mem_congr rfl key, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hfin]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (finrank_le_ncard_embeddings pres)) _

end ArtinAllFieldsProofs.CrystallinePath
