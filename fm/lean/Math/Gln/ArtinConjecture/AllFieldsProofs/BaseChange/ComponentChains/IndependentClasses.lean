import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.KummerCocycles
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GoodComponentLevelChain
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃

variable {p : ℕ} [Fact p.Prime]

theorem eq_one_of_mem_clKer_univ {K : Subgroup (𝔾 p)} (f : K →ₜ* Multiplicative ℤ_[p]) {x : K} (hx : x ∈ clKer K Set.univ) : f x = 1 := by
  have h : ∀ n : ℕ, PadicInt.toZModPow n (f x).toAdd = 0 := fun n => by
    let U : OpenSubgroup (Multiplicative ℤ_[p]) :=
      ⟨(AddMonoidHom.toMultiplicative (PadicInt.toZModPow (p := p) n).toAddMonoidHom).ker,
        (isOpen_discrete ({0} : Set (ZMod (p ^ n)))).preimage ((Qb.isLocallyConstant_toZModPow n).continuous.comp continuous_toAdd)⟩
    have : f x ∈ U := clKer_le_comap_open f U ⟨n, fun b => by
      show PadicInt.toZModPow n (b ^ p ^ n).toAdd = 0
      rw [toAdd_pow, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩ (fun w hw => absurd (Set.mem_univ w) hw) hx
    exact this
  exact toAdd_eq_zero.1 (PadicInt.ext_of_toZModPow.1 fun n => by rw [h n, map_zero])

theorem exists_desc_univ {K : Subgroup (𝔾 p)} (f : K →ₜ* Multiplicative ℤ_[p]) :
    ∃ φ : Cl K Set.univ →* Multiplicative ℤ_[p], ∀ x : K, φ (toCl K Set.univ x) = f x :=
  ⟨QuotientGroup.lift (clKer K Set.univ) f.toMonoidHom fun _ hx => eq_one_of_mem_clKer_univ f hx, fun _ => rfl⟩

variable {E : ImagQuad p} {F : Fld E}

theorem exists_local_two (S : F.Lev) {w : Place p} (h : w ∈ pPlaces p ∨ w.IsDeep F.G) :
    ∃ (φ : Fin 2 → Cl (w.D ⊓ F.G) Set.univ →* Multiplicative ℤ_[p]) (g : Fin 2 → F.G), (∀ j, ↑(g j) ∈ w.D) ∧
      (Matrix.of fun i j => (φ i (cl (w.D ⊓ F.G) Set.univ (g j : 𝔾 p))).toAdd).det ≠ 0 := by
  rcases h with h | h
  · obtain ⟨T, l, m, -, -, -, hD⟩ := C.exists_two_directions_ordinary F.odd F.le S.isLevel
    obtain ⟨g, k, hg, hk, e1, e2, e3⟩ := hD w.D (.inr ⟨w, h, rfl⟩)
    let r : Cl (w.D ⊓ F.G) Set.univ →ₜ* Cl F.G T := Cl.map inf_le_right (Set.subset_univ _)
    refine ⟨![l.toMonoidHom.comp r.toMonoidHom, m.toMonoidHom.comp r.toMonoidHom], ![g, k], by simp [Fin.forall_fin_two]; exact ⟨hg, hk⟩, ?_⟩
    have hr : ∀ x : F.G, ↑x ∈ w.D → r (cl (w.D ⊓ F.G) Set.univ (x : 𝔾 p)) = toCl F.G T x := fun x hx => by
      rw [Cl.map_cl inf_le_right (Set.subset_univ _) ⟨hx, x.2⟩, cl_coe]
    rw [Matrix.det_fin_two]
    simp [hr g hg, hr k hk, e1, e2, e3]
  · obtain ⟨q, rfl, hq⟩ := h.1.exists_marked F.K
    have hd : q.IsDeep F.G := ⟨hq, h⟩
    obtain ⟨f, hτ, hφ, -⟩ := hd.exists_coords
    obtain ⟨a, ha⟩ := exists_desc_univ ((⟨AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ_[p] ℤ_[p]), continuous_fst⟩ :
      Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative ℤ_[p]).comp f)
    obtain ⟨b, hb⟩ := exists_desc_univ ((⟨AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ_[p] ℤ_[p]), continuous_snd⟩ :
      Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative ℤ_[p]).comp f)
    refine ⟨![a, b], ![⟨q.τ, hd.isTau.1.2⟩, ⟨q.φ, hd.isFrob.mem⟩],
      by simp [Fin.forall_fin_two]; exact ⟨q.w.I_le_D hd.isTau.1.1, hd.isFrob.mem_D⟩, ?_⟩
    have c1 : cl (q.w.D ⊓ F.G) Set.univ q.τ = toCl _ Set.univ ⟨q.τ, Subgroup.mem_inf.2 ⟨q.w.I_le_D hd.isTau.1.1, hd.isTau.1.2⟩⟩ := cl_coe (⟨q.τ, Subgroup.mem_inf.2 ⟨q.w.I_le_D hd.isTau.1.1, hd.isTau.1.2⟩⟩ : ↥(q.w.D ⊓ F.G))
    have c2 : cl (q.w.D ⊓ F.G) Set.univ q.φ = toCl _ Set.univ ⟨q.φ, Subgroup.mem_inf.2 ⟨hd.isFrob.mem_D, hd.isFrob.mem⟩⟩ := cl_coe (⟨q.φ, Subgroup.mem_inf.2 ⟨hd.isFrob.mem_D, hd.isFrob.mem⟩⟩ : ↥(q.w.D ⊓ F.G))
    rw [Matrix.det_fin_two]
    simp [c1, c2, ha, hb, hτ, hφ]
    show ¬((1 : ℤ_[p]) * 1 - 0 * 0 = 0)
    simp

theorem exists_two_homs (U : F.Lev) {V : Set (Place p)} (hV : IsStable F.G V) (hd : ∀ w ∈ V, w ∈ U ∧ w.IsDeep F.G)
    (h1 : ∀ η ∈ U.homs (ZMod p), (∀ w ∈ V, Van η w) → ∃ c : ZMod p, η = c • F.σ) {w : Place p} (hw : w ∈ U) (hwV : w ∉ V)
    (h : w ∈ pPlaces p ∨ w.IsDeep F.G) :
    ∃ (η : Fin 2 → F.G → ℤ_[p]) (g : Fin 2 → F.G), (∀ i, η i ∈ U.homs ℤ_[p]) ∧ (Matrix.of fun i j => η i (g j)).det ≠ 0 ∧
      ∀ 𝔭 : Ideal U.Λ, U.Collides 𝔭 w → ∀ j, of ℤ_[p] (U.toCl (g j)) - 1 ∈ 𝔭 := by
  obtain ⟨a, ha, e⟩ := F.prime_eq_iff.1 (F.prime_place (F.prime w))
  have hp' : (F.prime w).place ∈ pPlaces p ∨ (F.prime w).place.IsDeep F.G :=
    h.imp (fun h => e ▸ Place.smul_mem_pPlaces.2 h) (fun h => e ▸ h.smul ha)
  obtain ⟨φ, g, hg, det⟩ := exists_local_two U hp'
  have hmem : (F.prime w).place ∈ U := e ▸ (U.smul_mem_iff ha).2 hw
  have hnot : (F.prime w).place ∉ V := fun k => hwV (by simpa [← e] using hV a⁻¹ (inv_mem ha) _ k)
  let v : U.primes := ⟨F.prime w, U.mem_primes.2 hmem⟩
  choose η hη hη' using fun i => exists_hom hV hd h1 ((φ i).comp (U.proj v).toMonoidHom)
  refine ⟨η, g, hη, ?_, fun 𝔭 hc j => ?_⟩
  · refine det_ne_of_eq det fun i j => ?_
    show η i (g j) = _
    rw [hη' i _ hmem hnot (g j) (hg j), U.loc_place]
    exact congrArg (fun x => (φ i x).toAdd) (U.proj_incl v _)
  · let a' : F.G := ⟨a, ha⟩
    have : U.toCl (g j) = U.toCl (a'⁻¹ * g j * a') := by simp only [map_mul, map_inv]; rw [mul_comm, mul_inv_cancel_left]
    rw [this]
    refine hc _ ?_
    show a⁻¹ * (g j : 𝔾 p) * a ∈ w.D
    have := hg j
    rwa [← e, Place.mem_D_smul] at this
where
  det_ne_of_eq {A B : Matrix (Fin 2) (Fin 2) ℤ_[p]} (h : B.det ≠ 0) (e : ∀ i j, A i j = B i j) : A.det ≠ 0 := by
    rwa [Matrix.ext e]

end ArtinAllFieldsProofs.GoodComponentLevelChain
