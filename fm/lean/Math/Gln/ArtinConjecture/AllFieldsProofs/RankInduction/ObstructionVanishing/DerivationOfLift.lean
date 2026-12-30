import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.JacobianCriterion.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PowerSeriesDerivations.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PowerSeriesRetract.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BasePointObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

section Alg
variable {O : Type} [CommRing O] [IsCNL O] {σ τ : Type}

theorem relFib_smul_eq_zero {L R : Type} [CommRing L] [CommRing R] (f : L →+* R) (𝔠 : Ideal L) (I 𝔭 : Ideal R)
    {y : R} (hy : y ∈ 𝔭) (x : I ⧸ ArtinAllFieldsProofs.SmoothOfDerivations.relFib f 𝔠 I 𝔭) : y • x = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_sup_left (Submodule.smul_mem_smul hy Submodule.mem_top)

theorem mem_relFib {L R : Type} [CommRing L] [CommRing R] (f : L →+* R) (𝔠 : Ideal L) (I 𝔭 : Ideal R) (x : I)
    (hx : (x : R) ∈ 𝔭 * I ⊔ 𝔠.map f) : x ∈ ArtinAllFieldsProofs.SmoothOfDerivations.relFib f 𝔠 I 𝔭 := by
  obtain ⟨a, ha, j, hj, hs⟩ := Submodule.mem_sup.1 hx
  have haI : a ∈ I := Ideal.mul_le_right ha
  have hjI : j ∈ I := by
    have : j = (x : R) - a := by rw [← hs, add_sub_cancel_left]
    rw [this]; exact I.sub_mem x.2 haI
  have hx' : x = ⟨a, haI⟩ + ⟨j, hjI⟩ := Subtype.ext hs.symm
  rw [hx']
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have hmap : (𝔭 • (⊤ : Submodule R I)).map I.subtype = 𝔭 • I := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    have ha' : a ∈ 𝔭 • I := ha
    rw [← hmap] at ha'
    obtain ⟨a', ha', e⟩ := ha'
    have : a' = ⟨a, haI⟩ := Subtype.ext e
    rwa [← this]
  · exact hj

theorem der_of_lift (e : σ → τ) (he : Function.Injective e) (f : Ser O σ →ₐ[O] Ser O τ) (hf : ∀ a, f (Ser.X O a) = Ser.X O (e a))
    (𝔠 : Ideal (Ser O σ)) (I 𝔭 : Ideal (Ser O τ)) [IsCNL (Ser O σ ⧸ 𝔠)] [IsCNL (Ser O τ ⧸ I)] (hI : I ≤ 𝔭)
    (hc : 𝔠 ≤ I.comap f) (lam : Ser O τ)
    (H : ∀ (C : Type) [CommRing C] [Algebra O C] [IsCNL C] (N : Ideal C) (g : Ser O τ →ₐ[O] C) [IsLocalHom g],
      N * N = ⊥ → (∀ y ∈ 𝔭, ∀ z ∈ N, g y * z = 0) → (∀ r ∈ I, g r ∈ N) → (∀ c ∈ 𝔠, g (f c) = 0) →
      ∃ δ : Ser O τ →ₗ[O] C, (∀ a b, δ (a * b) = g a * δ b + g b * δ a) ∧ (∀ u, δ u ∈ N) ∧ (∀ a, δ (f a) = 0) ∧
        ∀ r ∈ I, δ r = g lam * g r) :
    ∃ d : Derivation O (Ser O τ) (I ⧸ ArtinAllFieldsProofs.SmoothOfDerivations.relFib f.toRingHom 𝔠 I 𝔭), (∀ a, d (f a) = 0) ∧
      ∀ r : I, d r = lam • Submodule.Quotient.mk r := by
  classical
  obtain ⟨F, πσ, πτ, hcomm, hσ, hτ, hF, hrange⟩ := ArtinAllFieldsProofs.FiniteVariableRetract.exists_retract e he f hf 𝔠 I hc
  set ι : Ser O F →ₐ[O] Ser O τ := Ser.ev O (fun b : F => Ser.X O (b : τ)) with hι
  have hιX : ∀ b : F, ι (Ser.X O b) = Ser.X O (b : τ) := fun b => Ser.ev_X (fun b => Ser.X_mem _) b
  have hπι : πτ.comp ι = ι := Ser.hom_ext _ _ fun b => by
    rw [AlgHom.comp_apply, hιX, hF b b.2]
  have hidem : ∀ u, πτ (πτ u) = πτ u := fun u => by
    obtain ⟨w, hw⟩ := hrange u
    rw [← hw]; exact AlgHom.congr_fun hπι w
  have hσ' : ∀ c ∈ 𝔠, πσ c ∈ 𝔠 := fun c h => by simpa using 𝔠.sub_mem h (hσ c)
  have hτ' : ∀ r ∈ I, πτ r ∈ I := fun r h => by simpa using I.sub_mem h (hτ r)
  have hπ𝔭 : ∀ y ∈ 𝔭, πτ y ∈ 𝔭 := fun y h => by simpa using 𝔭.sub_mem h (hI (hτ y))
  have hfc : ∀ a, πτ (f a) = f (πσ a) := fun a => AlgHom.congr_fun hcomm a
  set J : Ideal (Ser O τ) := Ideal.map f 𝔠 with hJ
  set V : Ideal (Ser O τ) := Ideal.span (Set.range fun b => Ser.X O b - πτ (Ser.X O b)) with hV
  set K : Ideal (Ser O τ) := 𝔭 * I ⊔ J ⊔ V with hK
  have hJI : J ≤ I := Ideal.map_le_iff_le_comap.2 hc
  have hVI : V ≤ I := Ideal.span_le.2 (Set.range_subset_iff.2 fun b => hτ _)
  have hKI : K ≤ I := sup_le (sup_le Ideal.mul_le_right hJI) hVI
  have hsubV : ∀ r, r - πτ r ∈ V := Ser.sub_mem (AlgHom.id O _) πτ (fun b => Ideal.subset_span ⟨b, rfl⟩)
  have hIne : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have hKne : K ≠ ⊤ := ne_top_of_le_ne_top hIne hKI
  have : Nontrivial (Ser O τ ⧸ K) := Ideal.Quotient.nontrivial_iff.2 hKne
  have : IsNoetherianRing (Ser O τ ⧸ K) := by
    obtain ⟨eq, -⟩ := Ser.exists_equiv (O := O) (σ := F)
    have : IsNoetherianRing (Ser O F) := isNoetherianRing_of_ringEquiv _ eq.symm.toRingEquiv
    refine isNoetherianRing_of_surjective (Ser O F) _ ((Ideal.Quotient.mk K).comp ι.toRingHom) fun z => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨w, hw⟩ := hrange r
    refine ⟨w, ?_⟩
    show Ideal.Quotient.mk K (ι w) = Ideal.Quotient.mk K r
    rw [show ι w = πτ r from hw, Ideal.Quotient.eq]
    have := V.neg_mem (hsubV r)
    rw [neg_sub] at this
    exact Ideal.mem_sup_right this
  have : IsCNL (Ser O τ ⧸ K) := Ser.isCompleteNoetherianLocal_series_quotient hKne
  set g : Ser O τ →ₐ[O] Ser O τ ⧸ K := Ideal.Quotient.mkₐ O K with hg
  have hgmk : ∀ u, g u = Ideal.Quotient.mk K u := fun u => rfl
  have : IsLocalHom g := ⟨fun u hu => (IsLocalHom.of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective).1 u hu⟩
  set N : Ideal (Ser O τ ⧸ K) := I.map (Ideal.Quotient.mk K) with hN
  have hmemN : ∀ z ∈ N, ∃ r ∈ I, Ideal.Quotient.mk K r = z := fun z hz =>
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hz
  have hNN : N * N = ⊥ := by
    rw [hN, ← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact le_trans (Ideal.mul_mono_left hI) (le_sup_left.trans le_sup_left)
  have h𝔭N : ∀ y ∈ 𝔭, ∀ z ∈ N, g y * z = 0 := by
    intro y hy z hz
    obtain ⟨r, hr, rfl⟩ := hmemN z hz
    rw [hgmk, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact (le_sup_left.trans le_sup_left : 𝔭 * I ≤ K) (Ideal.mul_mem_mul hy hr)
  have hIN : ∀ r ∈ I, g r ∈ N := fun r hr => Ideal.mem_map_of_mem _ hr
  have h𝔠 : ∀ c ∈ 𝔠, g (f c) = 0 := fun c hc' => by
    rw [hgmk, Ideal.Quotient.eq_zero_iff_mem]
    exact (le_sup_right.trans le_sup_left : J ≤ K) (Ideal.mem_map_of_mem f hc')
  obtain ⟨δ, hδ, hδN, hδf, hδI⟩ := H (Ser O τ ⧸ K) N g hNN h𝔭N hIN h𝔠
  let M := I ⧸ ArtinAllFieldsProofs.SmoothOfDerivations.relFib f.toRingHom 𝔠 I 𝔭
  have hJ' : Ideal.map f.toRingHom 𝔠 = J := rfl
  have exists_place_above₆ : ∀ x : I, (x : Ser O τ) ∈ 𝔭 * I ⊔ J → Submodule.Quotient.mk (p := ArtinAllFieldsProofs.SmoothOfDerivations.relFib f.toRingHom 𝔠 I 𝔭) x = 0 :=
    fun x hx => (Submodule.Quotient.mk_eq_zero _).2 (mem_relFib f.toRingHom 𝔠 I 𝔭 x (hJ' ▸ hx))
  have hπK : K ≤ (𝔭 * I ⊔ J).comap πτ := by
    refine sup_le (sup_le ?_ ?_) ?_
    · refine Ideal.mul_le.2 fun y hy s hs => ?_
      rw [Ideal.mem_comap, map_mul]
      exact Ideal.mem_sup_left (Ideal.mul_mem_mul (hπ𝔭 y hy) (hτ' s hs))
    · refine Ideal.map_le_iff_le_comap.2 fun c hc' => ?_
      rw [Ideal.mem_comap, Ideal.mem_comap, hfc]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem f (hσ' c hc'))
    · refine Ideal.span_le.2 (Set.range_subset_iff.2 fun b => ?_)
      simp only [SetLike.mem_coe, Ideal.mem_comap, map_sub, hidem, sub_self]
      exact zero_mem _
  let Φ : I → M := fun r => Submodule.Quotient.mk ⟨πτ r, hτ' r r.2⟩
  have hΦwd : ∀ r r' : I, Ideal.Quotient.mk K r = Ideal.Quotient.mk K r' → Φ r = Φ r' := by
    intro r r' h
    rw [Ideal.Quotient.eq] at h
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub]
    apply exists_place_above₆
    have := hπK h
    rwa [Ideal.mem_comap, map_sub] at this
  have hΦadd : ∀ r r' : I, Φ (r + r') = Φ r + Φ r' := fun r r' => by
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (by simp)
  have hΦsmul : ∀ (u : Ser O τ) (r : I), Φ (u • r) = u • Φ r := fun u r => by
    show Submodule.Quotient.mk _ = u • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub]
    apply exists_place_above₆
    have e1 : ((⟨πτ ↑(u • r), hτ' _ (u • r).2⟩ - u • ⟨πτ r, hτ' r r.2⟩ : I) : Ser O τ) = (πτ u - u) * πτ r := by
      simp [map_mul, smul_eq_mul]; ring
    rw [e1]
    refine Ideal.mem_sup_left (Ideal.mul_mem_mul ?_ (hτ' r r.2))
    have := hI (hτ u)
    simpa using 𝔭.neg_mem this
  let secF : (Ser O τ ⧸ K) → M := fun z => if h : ∃ r : I, Ideal.Quotient.mk K r = z then Φ h.choose else 0
  have hsec : ∀ r : I, secF (Ideal.Quotient.mk K r) = Φ r := fun r => by
    have h : ∃ r' : I, Ideal.Quotient.mk K r' = Ideal.Quotient.mk K r := ⟨r, rfl⟩
    simp only [secF, dif_pos h]
    exact hΦwd _ _ h.choose_spec
  have hrep : ∀ z ∈ N, ∃ r : I, Ideal.Quotient.mk K r = z := fun z hz => by
    obtain ⟨r, hr, e⟩ := hmemN z hz; exact ⟨⟨r, hr⟩, e⟩
  have hsecadd : ∀ z ∈ N, ∀ z' ∈ N, secF (z + z') = secF z + secF z' := fun z hz z' hz' => by
    obtain ⟨r, rfl⟩ := hrep z hz; obtain ⟨r', rfl⟩ := hrep z' hz'
    rw [← map_add, ← Submodule.coe_add, hsec, hsec, hsec, hΦadd]
  have hsecmul : ∀ (a : Ser O τ), ∀ z ∈ N, secF (g a * z) = a • secF z := fun a z hz => by
    obtain ⟨r, rfl⟩ := hrep z hz
    rw [hgmk, ← map_mul, show a * (r : Ser O τ) = ((a • r : I) : Ser O τ) from rfl, hsec, hsec, hΦsmul]
  have hsec0 : secF 0 = 0 := by
    have h0 := hsec 0
    simp only [ZeroMemClass.coe_zero, map_zero] at h0
    rw [h0]; exact exists_place_above₆ _ (by simp)
  let E : Ser O τ →ₗ[O] M :=
    { toFun := fun u => secF (δ u)
      map_add' := fun u v => by simp only [map_add]; exact hsecadd _ (hδN u) _ (hδN v)
      map_smul' := fun c u => by
        simp only [map_smul, RingHom.id_apply]
        rw [Algebra.smul_def, show algebraMap O (Ser O τ ⧸ K) c = g (algebraMap O (Ser O τ) c) from (g.commutes c).symm,
          hsecmul _ _ (hδN u), algebraMap_smul] }
  have hE : ∀ a b, E (a * b) = a • E b + b • E a := fun a b => by
    show secF (δ (a * b)) = a • secF (δ b) + b • secF (δ a)
    rw [hδ, hsecadd _ (N.mul_mem_left _ (hδN b)) _ (N.mul_mem_left _ (hδN a)), hsecmul _ _ (hδN b), hsecmul _ _ (hδN a)]
  let Ed : Derivation O (Ser O τ) M := Derivation.mk' E hE
  let m : τ → M := fun b => lam • Submodule.Quotient.mk ⟨Ser.X O b - πτ (Ser.X O b), hτ _⟩
  obtain ⟨D', hD'X, hD'φ⟩ := ArtinAllFieldsProofs.PowerSeriesDerivation.ser_exists_der (O := O) (M := M) m
  have hD'ι : ∀ w, D' (ι w) = 0 := hD'φ (fun b : F => (b : τ)) ι hιX fun b => by
    have : (⟨Ser.X O (b : τ) - πτ (Ser.X O (b : τ)), hτ _⟩ : I) = 0 := Subtype.ext (by simp [hF b b.2])
    simp only [m, this, Submodule.Quotient.mk_zero, smul_zero]
  have hD'π : ∀ r, D' (πτ r) = 0 := fun r => by
    obtain ⟨w, hw⟩ := hrange r; rw [← hw]; exact hD'ι w
  have hD'f : ∀ a, D' (f a) = 0 := hD'φ e f hf fun a => by
    show lam • Submodule.Quotient.mk _ = 0
    rw [exists_place_above₆ _ ?_, smul_zero]
    show Ser.X O (e a) - πτ (Ser.X O (e a)) ∈ _
    rw [← hf, hfc, ← map_sub]
    exact Ideal.mem_sup_right (Ideal.mem_map_of_mem f (by simpa using hσ (Ser.X O a)))
  have hD'V : ∀ v ∈ V, ∀ hv : v ∈ I, D' v = lam • Submodule.Quotient.mk (p := ArtinAllFieldsProofs.SmoothOfDerivations.relFib f.toRingHom 𝔠 I 𝔭) ⟨v, hv⟩ := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      intro _
      rw [map_sub, hD'X, hD'π, sub_zero]
    | zero =>
      intro _
      rw [map_zero, show (⟨0, _⟩ : I) = 0 from rfl, Submodule.Quotient.mk_zero, smul_zero]
    | add x y hx hy ihx ihy =>
      intro hxy
      rw [map_add, ihx (hVI hx), ihy (hVI hy), ← smul_add, ← Submodule.Quotient.mk_add]
      rfl
    | smul a x hx ih =>
      intro hax
      show D' (a * x) = lam • Submodule.Quotient.mk ⟨a * x, hax⟩
      rw [Derivation.leibniz, ih (hVI hx), relFib_smul_eq_zero _ _ _ _ (hI (hVI hx)), add_zero, smul_comm,
        ← Submodule.Quotient.mk_smul]
      rfl
  refine ⟨D' + Ed, fun a => ?_, fun r => ?_⟩
  · rw [Derivation.add_apply, hD'f, zero_add]
    show secF (δ (f a)) = 0
    rw [hδf, hsec0]
  · rw [Derivation.add_apply]
    have h1 : D' r = lam • Submodule.Quotient.mk (p := ArtinAllFieldsProofs.SmoothOfDerivations.relFib f.toRingHom 𝔠 I 𝔭)
        ⟨(r : Ser O τ) - πτ r, I.sub_mem r.2 (hτ' r r.2)⟩ := by
      have := hD'V _ (hsubV r) (I.sub_mem r.2 (hτ' r r.2))
      rwa [map_sub, hD'π, sub_zero] at this
    have h2 : Ed r = lam • Φ r := by
      show secF (δ r) = _
      rw [hδI r r.2, hgmk, hgmk, ← map_mul, show lam * (r : Ser O τ) = ((lam • r : I) : Ser O τ) from rfl, hsec, hΦsmul]
    rw [h1, h2, ← smul_add, ← Submodule.Quotient.mk_add]
    congr 2
    exact Subtype.ext (by simp)
end Alg

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem toLoc_X (a : LCo D.K n) : toLoc O D.K n (Ser.X O a) = Ser.X O (SCo.loc a) := by
  have e : ∀ b, (uS O D.K n).toLoc.co b = Ser.X O (SCo.loc b) := fun b => by
    rw [show (uS O D.K n).toLoc = Loc.of fun b => Ser.X O (SCo.loc b) from rfl, Rep.loc_co_of]
  show Ser.ev O (uS O D.K n).toLoc.co (Ser.X O a) = _
  rw [Ser.ev_X (fun b => (e b).symm ▸ Ser.X_mem _) a, e]

end ArtinAllFieldsProofs.BasePointObstruction
