import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.Statement

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

def vectorMapRingHom {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) {ι : Type} (w : ι → R) : ι → S :=
  fun i => ψ (w i)

def modelRingConnection {R : Type} [CommRing R] (D : R → R) (A : Matrix (Fin r) (Fin r) R) (w : Fin r → R) :
    Fin r → R := fun i => D (w i) + (A *ᵥ w) i

theorem vm_add₂ {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) {ι : Type} (w w' : ι → R) :
    vectorMapRingHom ψ (w + w') = vectorMapRingHom ψ w + vectorMapRingHom ψ w' := by
  funext i; simp [vectorMapRingHom]

theorem vm_sub {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) {ι : Type} (w w' : ι → R) :
    vectorMapRingHom ψ (w - w') = vectorMapRingHom ψ w - vectorMapRingHom ψ w' := by
  funext i; simp [vectorMapRingHom]

theorem vm_smul {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) {ι : Type} (a : R) (w : ι → R) :
    vectorMapRingHom ψ (a • w) = ψ a • vectorMapRingHom ψ w := by
  funext i; simp [vectorMapRingHom]

theorem vm_sum {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) {ι κ : Type} (s : Finset κ)
    (w : κ → ι → R) : vectorMapRingHom ψ (∑ k ∈ s, w k) = ∑ k ∈ s, vectorMapRingHom ψ (w k) := by
  funext i; simp [vectorMapRingHom, map_sum, Finset.sum_apply]

theorem vm_zero₂ {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) {ι : Type} :
    vectorMapRingHom ψ (0 : ι → R) = 0 := by
  funext i; simp [vectorMapRingHom]

theorem vm_mulVec₂ {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) {ι κ : Type} [Fintype κ]
    (M : Matrix ι κ R) (w : κ → R) : vectorMapRingHom ψ (M *ᵥ w) = M.map ψ *ᵥ vectorMapRingHom ψ w := by
  funext i; exact RingHom.map_mulVec ψ M w i

theorem vm_single_one {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) {ι : Type} [DecidableEq ι]
    (j : ι) : vectorMapRingHom ψ (Pi.single j (1 : R)) = Pi.single j 1 := by
  funext i; by_cases h : i = j
  · subst h; simp [vectorMapRingHom]
  · simp [vectorMapRingHom, Pi.single_apply, h]

theorem eq_of_vm_eq {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) (hψ : Function.Injective ψ)
    {ι : Type} {w w' : ι → R} (h : vectorMapRingHom ψ w = vectorMapRingHom ψ w') : w = w' := by
  funext i; exact hψ (congrFun h i)

theorem sum_smul_sum_smul_eq {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {m : ℕ}
    (a : Fin m → R) (T : Matrix (Fin m) (Fin m) R) (b : Fin m → M) :
    ∑ i, a i • ∑ k, T k i • b k = ∑ k, (∑ i, T k i * a i) • b k := by
  simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

theorem mulVec_sum_smul {S : Type} [CommRing S] {m : ℕ} (B : Matrix (Fin r) (Fin r) S)
    (c : Fin m → S) (v : Fin m → Fin r → S) : B *ᵥ (∑ j, c j • v j) = ∑ j, c j • B *ᵥ v j := by
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul]

theorem point_D_mulVec (y : Point CC μ0 r) (B : Matrix (Fin r) (Fin r) y.Ψ) (v : Fin r → y.Ψ) :
    (fun i => y.D ((B *ᵥ v) i)) = B.map y.D *ᵥ v + B *ᵥ (fun i => y.D (v i)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.map_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem point_na_apply (y : Point CC μ0 r) (v : Fin r → y.Ψ) :
    y.na v = (fun i => y.D (v i)) + y.A *ᵥ v := rfl

theorem na_mulVec_vm_of_gauge (y : Point CC μ0 r) {R : Type} [CommRing R] (ψ : R →+* y.Ψ) (D : R → R)
    (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) (Fin r) y.Ψ) (hD : ∀ f, ψ (D f) = y.D (ψ f))
    (hB : y.Gauge B (A.map ψ)) (w : Fin r → R) :
    y.na (B *ᵥ vectorMapRingHom ψ w) = B *ᵥ vectorMapRingHom ψ (modelRingConnection D A w) := by
  have hv : vectorMapRingHom ψ (modelRingConnection D A w) = (fun i => y.D (vectorMapRingHom ψ w i)) + A.map ψ *ᵥ vectorMapRingHom ψ w := by
    funext i
    simp only [vectorMapRingHom, modelRingConnection, Pi.add_apply, map_add, hD]
    rw [RingHom.map_mulVec]; rfl
  rw [point_na_apply, point_D_mulVec, hv, Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    ← hB.2, Matrix.add_mulVec]
  abel

theorem point_na_smul (y : Point CC μ0 r) (f : y.Ψ) (v : Fin r → y.Ψ) :
    y.na (f • v) = y.D f • v + f • y.na v := by
  rw [point_na_apply, point_na_apply, Matrix.mulVec_smul]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

theorem point_sh_apply (y : Point CC μ0 r) (x : CC) (v : Fin r → y.Ψ) : y.sh x v = y.na v - x • v := by
  simp [Point.sh]

theorem point_sh_smul (y : Point CC μ0 r) (x : CC) (f : y.Ψ) (v : Fin r → y.Ψ) :
    y.sh x (f • v) = y.D f • v + f • y.sh x v := by
  rw [point_sh_apply, point_sh_apply, point_na_smul, smul_sub, smul_comm f x v]
  abel

theorem point_smul_eq_algebraMap_smul (y : Point CC μ0 r) (c : CC) (v : Fin r → y.Ψ) :
    c • v = algebraMap CC y.Ψ c • v := (algebraMap_smul y.Ψ c v).symm

end
end AbsoluteGrothendieck.DifferentialModuleFamily
