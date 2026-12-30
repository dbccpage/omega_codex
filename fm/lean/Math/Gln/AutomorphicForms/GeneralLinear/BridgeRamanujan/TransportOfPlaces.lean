import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Lemmas

open Filter Topology

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.AdelicTransport

variable {T T' : Type} [CommRing T] [CommRing T'] {n : ℕ} (Φ : T ≃+* T')

def M (g : Mat n T) : Mat n T' := fun a b => Φ (g a b)
theorem M_s (g : Mat n T') : M Φ (M Φ.symm g) = g := funext₂ fun _ _ => Φ.apply_symm_apply _
theorem s_M (g : Mat n T) : M Φ.symm (M Φ g) = g := funext₂ fun _ _ => Φ.symm_apply_apply _
theorem M_surj : Function.Surjective (M Φ : Mat n T → Mat n T') := fun g => ⟨_, M_s Φ g⟩
theorem M_inj {g h : Mat n T} : M Φ g = M Φ h ↔ g = h := ⟨fun e => by rw [← s_M Φ g, e, s_M], congrArg _⟩
theorem M_mul (g h : Mat n T) : mul (M Φ g) (M Φ h) = M Φ (mul g h) := by
  funext a c
  simp only [mul, M, sum_ofFn]
  exact (Finset.sum_congr rfl fun b _ => (map_mul Φ _ _).symm).trans (map_sum Φ _ _).symm
theorem matrixMap_dia (t : Fin n → T) : M Φ (diagonalMatrix t) = diagonalMatrix fun a => Φ (t a) := by
  funext a b
  simp only [M, diagonalMatrix]
  split_ifs
  · rfl
  · exact map_zero Φ
theorem M_one : (diagonalMatrix fun _ => 1 : Mat n T') = M Φ (diagonalMatrix fun _ => 1) :=
  (congrArg diagonalMatrix (funext fun _ => (map_one Φ).symm)).trans (matrixMap_dia Φ _).symm
theorem mul_one_iff {g h : Mat n T} : (mul (M Φ g) (M Φ h) = diagonalMatrix fun _ => 1) ↔ mul g h = diagonalMatrix fun _ => 1 := by
  rw [M_mul, M_one Φ, M_inj]
theorem inv_M {g : Mat n T} : Inv (M Φ g) ↔ Inv g :=
  (M_surj Φ).exists.trans (exists_congr fun _ => mul_one_iff Φ)
theorem uni_M {k : ℕ} {g : Mat n T} : Uni k (M Φ g) ↔ Uni k g :=
  forall₂_congr fun a b => or_congr_right (by rw [M_one Φ]; exact Φ.injective.eq_iff)
theorem mul_iff {x y z : T} : Φ x * Φ y = Φ z ↔ x * y = z := by rw [← map_mul, Φ.injective.eq_iff]
theorem sub_eq (x y : T) : Φ x + -Φ y = Φ (x + -y) := by rw [map_add, map_neg]

variable [TopologicalSpace T] [TopologicalSpace T'] {Φ}
theorem symm (h : Iso Φ) : Iso Φ.symm := ⟨h.2, h.1⟩
theorem small1 (h : Iso Φ) {x : T} (k : Small x) : Small (Φ x) := by
  rw [small_iff] at k ⊢
  have := (h.1.tendsto 0).comp k
  rw [map_zero] at this
  exact this.congr fun m => map_pow Φ x m
theorem small (h : Iso Φ) {x : T} : Small (Φ x) ↔ Small x :=
  ⟨fun k => Φ.symm_apply_apply x ▸ small1 (symm h) k, small1 h⟩
variable (h : Iso Φ) {e : T}
include h
theorem pr {x : T} : InFactorPrimeIdeal (Φ e) (Φ x) ↔ InFactorPrimeIdeal e x := and_congr (mul_iff Φ) (small h)
theorem in_ {x : T} : In (Φ e) (Φ x) ↔ In e x :=
  and_congr (mul_iff Φ) (Φ.surjective.forall.trans (forall_congr' fun y => imp_congr (pr h)
    ((Iff.of_eq (congrArg (InFactorPrimeIdeal (Φ e)) (map_mul Φ x y).symm)).trans (pr h))))
theorem unif {x : T} : Unif (Φ e) (Φ x) ↔ Unif e x :=
  and_congr (pr h) (Φ.surjective.forall.trans (forall_congr' fun _ => imp_congr (pr h)
    (Φ.surjective.exists.trans (exists_congr fun _ => and_congr (in_ h) (eq_comm.trans ((mul_iff Φ).trans eq_comm))))))
theorem inM {k : Mat n T} : SubOneIntegralInFactor (Φ e) (M Φ k) ↔ SubOneIntegralInFactor e k :=
  forall₂_congr fun a b => by
    rw [M_one Φ]
    exact (Iff.of_eq (congrArg (In (Φ e)) (sub_eq Φ _ _))).trans (in_ h)
theorem max {k : Mat n T} : Max (Φ e) (M Φ k) ↔ Max e k :=
  and_congr (inM h) ((M_surj Φ).exists.trans (exists_congr fun _ => and_congr (inM h) (mul_one_iff Φ)))
theorem cos {k t x : Mat n T} : (∃ k', Max (Φ e) k' ∧ mul (M Φ k) (M Φ t) = mul (M Φ x) k') ↔ ∃ k', Max e k' ∧ mul k t = mul x k' :=
  (M_surj Φ).exists.trans (exists_congr fun _ => and_congr (max h) (by rw [M_mul, M_mul, M_inj]))
theorem reps {r : ℕ} {t : Mat n T} {x : Fin r → Mat n T} : Reps (Φ e) (M Φ t) (fun i => M Φ (x i)) ↔ Reps e t x :=
  and_congr (forall_congr' fun _ => (M_surj Φ).exists.trans (exists_congr fun _ => (M_surj Φ).exists.trans (exists_congr fun _ =>
      and_congr (max h) (and_congr (max h) (by rw [M_mul, M_mul, M_inj])))))
    ((M_surj Φ).forall.trans (forall_congr' fun _ => imp_congr (max h) (exists_congr fun _ => and_congr (cos h)
      (forall_congr' fun _ => imp_congr_left (cos h)))))
theorem place {ε : T} {q : ℕ} (p : IsPlace e ε q) : IsPlace (Φ e) (Φ ε) q where
  idem := (mul_iff Φ).2 p.idem
  ne := fun k => p.ne (Φ.injective (k.trans (map_zero Φ).symm))
  fin := ((mul_iff Φ).2 p.fin).trans (map_zero Φ)
  min := Φ.surjective.forall.2 fun f k => (p.min f ((mul_iff Φ).1 k)).imp
    (fun k => ((mul_iff Φ).2 k).trans (map_zero Φ)) (mul_iff Φ).2
  card := by
    obtain ⟨ρ, a, b⟩ := p.card
    have t : ∀ x y, InFactorPrimeIdeal (Φ e) (Φ x + -Φ y) ↔ InFactorPrimeIdeal e (x + -y) := fun x y => (Iff.of_eq (congrArg (InFactorPrimeIdeal (Φ e)) (sub_eq Φ x y))).trans (pr h)
    refine ⟨fun i => Φ (ρ i), fun i => (in_ h).2 (a i), Φ.surjective.forall.2 fun x k => ?_⟩
    obtain ⟨i, c, d⟩ := b x ((in_ h).1 k)
    exact ⟨i, (t _ _).2 c, fun j k => d j ((t _ _).1 k)⟩

end GeneralLinearForms.RamanujanBridge.AdelicTransport
