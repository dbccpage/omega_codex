import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

section Frame
variable {B B' : Type} [CommRing B] [CommRing B'] {n : ℕ}

theorem map_uconj (f : B →+* B') (t : Fin n → B) (k : Mat n B) (g : El n B) :
    (unipotentConj t k g).map f = unipotentConj (f ∘ t) (k.map f) (g.map f) := by
  have h0 : (⟨uinv t k, 0⟩ : El n B).map f = ⟨uinv (f ∘ t) (k.map f), 0⟩ := by
    ext <;> simp [El.map, map_unipotentInverse]
  have h1 : (⟨k, 0⟩ : El n B).map f = ⟨k.map f, 0⟩ := by ext <;> simp [El.map]
  simp only [unipotentConj, map_groupMul, h0, h1]

theorem map_frameSol (f : B →+* B') (G : WildPrime D.K → Mat n B) (P : Sol D.K n B) :
    (frameSol G P).map f = frameSol (fun v => (G v).map f) (P.map f) := by
  have h1 : ∀ v, (⟨G v, 0⟩ : El n B).map f = ⟨(G v).map f, 0⟩ := fun v => by ext <;> simp [El.map]
  simp only [frameSol, Sol.map, Loc.map, map_uconj, map_groupMul, h1]

theorem frameSol_one (P : Sol D.K n B) : frameSol (fun _ => (1 : Mat n B)) P = P := by
  have : (⟨(1 : Mat n B), 0⟩ : El n B) = 1 := rfl
  simp only [frameSol, one_unipotentConj, this, groupMul_one]

theorem frameSol_co_mem [IsLocalRing B] {G : WildPrime D.K → Mat n B} {P : Sol D.K n B}
    (hP : ∀ a, P.co a ∈ maximalIdeal B) (hG : ∀ v i l, (G v - 1) i l ∈ maximalIdeal B) (a : SCo D.K n) :
    (frameSol G P).co a ∈ maximalIdeal B := by
  let f := IsLocalRing.residue B
  rw [← IsLocalRing.residue_eq_zero_iff, ← Rep.sol_co_map (f := f), map_frameSol]
  have hP' : P.map f = Sol.of fun _ => 0 := by
    rw [← Rep.sol_of_co (P.map f)]
    congr 1; funext a; rw [Rep.sol_co_map, IsLocalRing.residue_eq_zero_iff]; exact hP a
  have hG' : (fun v => (G v).map f) = fun _ => (1 : Mat n (IsLocalRing.ResidueField B)) := by
    funext v; ext i l
    have := hG v i l
    rw [← IsLocalRing.residue_eq_zero_iff] at this
    simp only [Matrix.sub_apply, map_sub] at this
    simp only [Matrix.map_apply]
    rw [sub_eq_zero] at this; rw [this]
    by_cases h : i = l <;> simp [Matrix.one_apply, h]
  rw [hP', hG', frameSol_one, Rep.sol_co_of]

theorem frameSol_dat (G : WildPrime D.K → Mat n B) (P : Sol D.K n B) : (frameSol G P).dat = P.dat := rfl

variable {σ : Type}

theorem comp_data (f : 𝒰 O D.K n →ₐ[O] Ser O σ) : f.comp (data O D.K n) = (((uS O D.K n).map f).dat).hom O := by
  rw [← Dat.hom_map (f.comp (data O D.K n))]
  congr 1
  rw [show ((uS O D.K n).map f).dat = (uS O D.K n).dat.map f from Sol.dat_map _ (f : 𝒰 O D.K n →+* Ser O σ), ← map_data]
  rfl

end Frame

variable (k : ℕ)

theorem blowupTautSolution_co_mem (a : SCo D.K (k + k + 1)) : (blowupTautSolution O k).co a ∈ maximalIdeal (Ser O (Option (WCo D k))) := by
  rw [blowupTautSolution, Rep.sol_co_of]; exact Ser.X_mem _

theorem frameMat_sub_mem (μ : Ser O (Option (WCo D k))) (hμ : μ ∈ maximalIdeal _) (v : WildPrime D.K) (i l : Fin (k + k + 1 + 1)) :
    (frameMat k μ v - 1) i l ∈ maximalIdeal (Ser O (Option (WCo D k))) := by
  simp only [frameMat, add_sub_cancel_left]
  split_ifs <;> simp only [Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply] <;>
    first | exact Ideal.zero_mem _ | exact Ideal.mul_mem_right _ _ hμ

theorem incl_X {σ : Type} (i : σ) : incl O σ (Ser.X O i) = Ser.X O (some i) :=
  val_injective O (Option σ) (by rw [val_incl, val_X, val_X, MvPowerSeries.rename_X]; rfl)

theorem solutionInclusion_X (s : SCo D.K (k + k + 1)) : solutionInclusion O k (Ser.X O s) = Ser.X O (.inl s) :=
  Ser.ev_X (fun _ => Ser.X_mem _) s

theorem blowupTautSolution_hom : (blowupTautSolution O k).hom O = (incl O (WCo D k)).comp (solutionInclusion O k) := by
  rw [← Sol.hom_map ((incl O (WCo D k)).comp (solutionInclusion O k))]
  congr 1
  rw [uS, Rep.sol_map_of, blowupTautSolution]
  congr 1; funext s
  rw [AlgHom.comp_apply, solutionInclusion_X, incl_X]

theorem flagHom_comp_data : (flagHom O k).comp (data O D.K (k + k + 1)) =
    ((incl O (WCo D k)).comp (solutionInclusion O k)).comp (data O D.K (k + k + 1)) := by
  rw [comp_data, comp_data, flagHom,
    Sol.map_hom (frameSol_co_mem (blowupTautSolution_co_mem (O := O) k) (frameMat_sub_mem (O := O) k _ (neg_mem (Ser.X_mem _)))),
    frameSol_dat, ← blowupTautSolution_hom, Sol.map_hom (blowupTautSolution_co_mem (O := O) k)]

theorem splitHom_comp_data : (splitHom O k).comp (data O D.K (k + k + 1)) =
    ((incl O (WCo D k)).comp (solutionInclusion O k)).comp (data O D.K (k + k + 1)) := by
  rw [comp_data, comp_data, splitHom,
    Sol.map_hom (frameSol_co_mem (blowupTautSolution_co_mem (O := O) k) (frameMat_sub_mem (O := O) k _ (Ser.X_mem _))),
    frameSol_dat, ← blowupTautSolution_hom, Sol.map_hom (blowupTautSolution_co_mem (O := O) k)]

variable {k}

theorem hecke_comap_eq {S : D.K.Lev} {b₀ : ℕ} {𝔡 : Ideal (Ser O (WCo D k))} {a m : Ser O (WCo D k)}
    {ψ : 𝒰 O D.K (k + k + 1) →ₐ[O] Ser O (Option (WCo D k))}
    (hψ : ψ.comp (data O D.K (k + k + 1)) = ((incl O (WCo D k)).comp (solutionInclusion O k)).comp (data O D.K (k + k + 1)))
    (r₁ : RegAt (wAll O k S b₀) 𝔡) (r₂ : RegAt (wAll O k S b₀ ⊔ Ideal.span {a}) 𝔡)
    (r₃ : m ∉ sat (wAll O k S b₀ ⊔ Ideal.span {a}) 𝔡) :
    hecke ((sat ((wAll O k S b₀).map (incl O (WCo D k)) ⊔
        Ideal.span {incl O (WCo D k) a - incl O (WCo D k) m * Ser.X O none}) (𝔡.comap (restr O (WCo D k)))).comap ψ) =
      (sat (wAll O k S b₀) 𝔡).comap ((solutionInclusion O k).comp (data O D.K (k + k + 1))) := by
  rw [← comap_sat_blowUp r₁ r₂ r₃]
  ext r
  simp only [hecke, Ideal.mem_comap]
  rw [← AlgHom.comp_apply ψ, hψ]
  rfl

theorem hecke_twoFlags_of (hR : WRegHead O D k) (hB : WBlowHead O D k) {𝔶 : Ideal (𝒰 O D.K (k + k + 1))}
    {S : D.K.Lev} (U : IsUnobstructed₃ 𝔶 S) {b : ℕ} (h : b + 2 * D.b ≤ k) (e : ℕ) :
    hecke (twoFlags 𝔶 S b e) = hecke ((split D b k).locus 𝔶 S) := by
  obtain ⟨hs, -, hf⟩ := hB 𝔶 S U b h
  obtain ⟨r₁, r₂, r₃, r₄⟩ := hR 𝔶 S U b b h (Or.inl rfl)
  rw [← (hf e).1, ← hs]
  exact (hecke_comap_eq (flagHom_comp_data (O := O) k) r₁ (r₄ e 1 (Or.inl rfl)).1 (r₄ e 1 (Or.inl rfl)).2).trans
    (hecke_comap_eq (splitHom_comp_data (O := O) k) r₁ r₂ r₃).symm

theorem hecke_secondFlag_of (hR : WRegHead O D k) (hB : WBlowHead O D k) {𝔶 : Ideal (𝒰 O D.K (k + k + 1))}
    {S : D.K.Lev} (U : IsUnobstructed₃ 𝔶 S) {b : ℕ} (h : b + 2 * D.b ≤ k) (e : ℕ) :
    hecke (sat (((blk D b).locus 𝔶 S).comap (turn O D _ e) ⊔ (blk D (k + 1 + b)).locus 𝔶 S) ((tied D b).locus 𝔶 S)) =
      hecke ((split D (k + 1 + b) k).locus 𝔶 S) := by
  obtain ⟨-, hs, hf⟩ := hB 𝔶 S U b h
  obtain ⟨r₁, r₂, r₃, r₄⟩ := hR 𝔶 S U b (k + 1 + b) h (Or.inr rfl)
  rw [← (hf e).2, ← hs]
  exact (hecke_comap_eq (flagHom_comp_data (O := O) k) r₁ (r₄ e (-1) (Or.inr rfl)).1 (r₄ e (-1) (Or.inr rfl)).2).trans
    (hecke_comap_eq (splitHom_comp_data (O := O) k) r₁ r₂ r₃).symm

theorem comap_sat_of_bijective {U : Type} [CommRing U] {φ : U →+* U} (hφ : Function.Bijective φ) {J 𝔭 : Ideal U}
    (h𝔭 : 𝔭.IsPrime) : (sat J 𝔭).comap φ = sat (J.comap φ) (𝔭.comap φ) := by
  ext r
  rw [Ideal.mem_comap, mem_sat_iff h𝔭, mem_sat_iff (Ideal.comap_isPrime φ 𝔭)]
  constructor
  · rintro ⟨u, hu, hur⟩
    obtain ⟨u', rfl⟩ := hφ.2 u
    exact ⟨u', hu, by rwa [Ideal.mem_comap, map_mul]⟩
  · rintro ⟨u, hu, hur⟩
    exact ⟨φ u, hu, by rwa [Ideal.mem_comap, map_mul] at hur⟩

theorem comap_sup_of_bijective {U : Type} [CommRing U] {φ : U →+* U} (hφ : Function.Bijective φ) (I J : Ideal U) :
    (I ⊔ J).comap φ = I.comap φ ⊔ J.comap φ := by
  let e := RingEquiv.ofBijective φ hφ
  have : ∀ K : Ideal U, K.comap φ = K.map e.symm := fun K => by
    rw [Ideal.map_symm]; rfl
  rw [this, this, this, Ideal.map_sup]

theorem hecke_split_of {A U : Type} [CommRing A] [CommRing U] (d : A →+* U) (s : A →+* A) (φ : U →+* U)
    (hφ : Function.Bijective φ) (hd : ∀ r, φ (d r) = d (s r)) {I₁ I₂ T Sp₁ Sp₂ : Ideal U} (hT : T.IsPrime)
    (hTφ : T.comap φ = T) (h₁ : (sat (I₁ ⊔ I₂.map φ) T).comap d = Sp₁.comap d)
    (h₂ : (sat (I₁.comap φ ⊔ I₂) T).comap d = Sp₂.comap d) : (Sp₁.comap d).comap s = Sp₂.comap d := by
  have key : (sat (I₁ ⊔ I₂.map φ) T).comap φ = sat (I₁.comap φ ⊔ I₂) T := by
    rw [comap_sat_of_bijective hφ hT, comap_sup_of_bijective hφ, Ideal.comap_map_of_bijective _ hφ, hTφ]
  rw [← h₁, ← h₂, ← key]
  ext r
  simp only [Ideal.mem_comap, hd]

theorem hecke_split_ofAlg {R A U : Type} [CommRing R] [CommRing A] [CommRing U] [Algebra R A] [Algebra R U]
    (d : A →ₐ[R] U) (s : A →ₐ[R] A) (φ : U →ₐ[R] U) (hφ : Function.Bijective φ) (hd : ∀ r, φ (d r) = d (s r))
    {I₁ I₂ T Sp₁ Sp₂ : Ideal U} (hT : T.IsPrime) (hTφ : T.comap φ = T)
    (h₁ : (sat (I₁ ⊔ I₂.map φ) T).comap d = Sp₁.comap d) (h₂ : (sat (I₁.comap φ ⊔ I₂) T).comap d = Sp₂.comap d) :
    (Sp₁.comap d).comap s = Sp₂.comap d :=
  hecke_split_of d.toRingHom s.toRingHom φ.toRingHom hφ hd hT hTφ h₁ h₂

theorem tied_isPrime {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} {S : D.K.Lev} (U : IsUnobstructed₃ 𝔶 S) {b : ℕ} (h : b + 2 * D.b ≤ k) :
    ((tied D b).locus 𝔶 S).IsPrime :=
  (U.nice (U.at_of_std (𝔠 := tied D b) (b := b) ⟨fun _ _ _ => rfl, fun _ hv => ⟨hv, ⟨k, by ring⟩, fun h => h, Or.inl (by omega)⟩⟩)).prime

end ArtinAllFieldsProofs.TwoFlagLocus
