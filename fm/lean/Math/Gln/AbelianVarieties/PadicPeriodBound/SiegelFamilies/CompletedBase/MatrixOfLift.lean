import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.TaylorMap

open MvPowerSeries Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.K
variable {A κ : Type} [CommRing A] [Fintype κ] {n g q : ℕ} [Fact q.Prime]

theorem symplecticMatrix_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) : (StandardAlternatingMatrix₂ R g).map φ = StandardAlternatingMatrix₂ S g := by
  ext i j
  simp only [StandardAlternatingMatrix₂, reindex_apply, submatrix_apply, map_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
    simp [one_apply, apply_ite φ]

theorem mul_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (T : Mx g R) :
    (Tᵀ * StandardAlternatingMatrix₂ R g * T - q • StandardAlternatingMatrix₂ R g).map φ = (T.map φ)ᵀ * StandardAlternatingMatrix₂ S g * T.map φ - q • StandardAlternatingMatrix₂ S g := by
  rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul, transpose_map, ← symplecticMatrix_map φ]
  congr 1
  ext i j
  exact map_nsmul φ _ _

theorem core (h1 : HatRow) (h2 : LiftRow) (h3 : ExRow) (h4 : HorRow) (h5 : MulRow) (X : Dat A n g κ) (q2 : q ≠ 2) (gen : X.Gen)
    (ru : X.Rules) (sm : X.Smo) (tf : X.Tf q) {i : MP (Fin n) ℤ →+* X.L} (et : Et i)
    (dξ : ∀ ν μ, X.D ν (i (MvPolynomial.X μ)) = if ν = μ then 1 else 0)
    (τ : X.L →+* PS n q) (hτ : ∀ x, τ x ∈ IntS q n) (τξ : ∀ ν, τ (i (MvPolynomial.X ν)) = MvPowerSeries.X ν) {s hs}
    (h0 : ∀ x, constantCoeff (τ x) ∈ frS s hs) (c : Fin n → Mx g X.L) (hc : ∀ ν a b, (c ν a b).1 = X.c ν a b) (J : Mx g (PS n q))
    (hJ : ∀ ν, J.map (pderiv (R := ℂ_[q]) ν) = (c ν).map τ * J) (J0 : J.map constantCoeff = 1) : Dsc J := by
  let δ : Fin n → X.L →+ X.L := fun ν => AddMonoidHom.mk' (fun x => ⟨X.D ν x, (ru.base.2 ν).1 x x.2⟩)
    fun a b => Subtype.ext (map_add (X.D ν) a.1 b.1)
  obtain ⟨Λ, _, ρ, D, σ, t, H⟩ := lam et δ (fun ν x y => Subtype.ext ((X.D ν).leibniz x.1 y.1))
    (fun ν μ x => Subtype.ext (ru.com.2.1 ν μ x)) (fun ν μ => Subtype.ext ((dξ ν μ).trans (by split_ifs <;> rfl))) τ hτ τξ h0
  have nt := t.domain_nontrivial
  obtain ⟨Y, π, e, ht, he⟩ := h1 q n g κ A Λ X 1 ρ q2 gen ru sm tf (one_mem _) (by simp) H.flat H.cpl nt D
    (fun ν x _ => H.hD ν x) H.com
  obtain ⟨F, fr, hF⟩ := h2 q n g κ A Λ X 1 ρ q2 gen ru sm tf (one_mem _) (by simp) H.flat H.cpl nt Y π e σ ht H.fr
  obtain ⟨T, h, nor⟩ := h3 q n n g κ Y Y ht.ok ht.ok F fr
  have has : Amb.Has F T := ⟨fr.1, h, nor.1⟩
  let ε : Λ →+* Y.A := Y.X.L.subtype.comp e.toRingHom
  have inj : Function.Injective ε := Subtype.val_injective.comp e.injective
  replace he : ∀ ν x, Y.X.D ν (ε x) = ε (D ν x) := he
  replace hF : ∀ k x, F k (ε x) = ε (σ x) := hF
  have hπ : ∀ x : X.L, π x = ε (ρ x) := ht.map.1
  have su : ∀ x ∈ Y.X.L, ∃ y, ε y = x := fun x hx => ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  choose U hU using fun a b => su _ (nor.1.1 a b)
  obtain rfl : (of U).map ε = T := Matrix.ext hU
  obtain ⟨k⟩ := ru.coc.1
  have hy : ∀ ν μ, Y.X.D ν (F k (Y.X.y μ)) = if ν = μ then ε (q * ρ (i (MvPolynomial.X ν)) ^ (q - 1)) else 0 := fun ν μ => by
    have : δ ν ⟨_, (ru.base.2 μ).2.2.1⟩ = if ν = μ then 1 else 0 :=
      Subtype.ext (((ru.base.2 ν).2.2.2 μ).trans (by split_ifs <;> rfl))
    rw [← (ht.map.2.2.2.2.2 μ).2.2, hπ ⟨_, (ru.base.2 μ).2.2.1⟩, hF, he, H.chain, H.hD, this]
    split_ifs <;> simp
  have hc' : ∀ ν, Y.X.c ν = (c ν).map (ε.comp ρ) := fun ν => by
    rw [← (ht.map.2.2.2.2.2 ν).2.1]
    exact Matrix.ext fun a b => (congrArg π (hc ν a b).symm).trans (hπ _)
  refine fin s hs ((of U).map t) J (fun ν => (c ν).map τ) (fun _ _ _ => hτ _) (fun _ _ => H.int _) hJ J0 ?_ fun ν => ?_
  · have := sub_eq_zero.2 (h5 q n n g κ Y Y ht.ok ht.ok F _ fr has)
    rw [← mul_map, ← Matrix.map_zero ε (map_zero ε)] at this
    rw [← sub_eq_zero, ← mul_map, Matrix.map_injective inj this, Matrix.map_zero _ (map_zero t)]
  · have := h4 q n n g κ Y Y ht.ok ht.ok F _ k ν has fun x hx => by
      obtain ⟨x, rfl⟩ := su x hx
      simp only [hy, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hF, he, he, hF, H.chain, map_mul]
    simp only [hy, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hc'] at this
    refine Matrix.ext fun a b => ?_
    have := congrFun₂ this a b
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.comp_apply, he, hF,
      ← map_mul, ← map_sum, ← map_add] at this
    have := congrArg t (inj this)
    simp only [map_add, map_mul, map_sum, map_pow, map_natCast, H.tD, H.tσ, H.ht, τξ] at this
    exact this

end MumfordTateTateForms.LG.LevelRing.K
