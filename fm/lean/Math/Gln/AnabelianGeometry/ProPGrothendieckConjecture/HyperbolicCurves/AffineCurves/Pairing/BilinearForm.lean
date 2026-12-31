import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.ContinuousExtension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.PadicSimpsonCocycles Matrix
@[ext] structure njH (C : Type) [CommRing C] where
  u : Cˣ
  d : C
  c : C
  e : C
variable {C : Type} [CommRing C]
instance instMulPairingGroup : Mul (njH C) := ⟨fun a b => ⟨a.u * b.u, a.d * b.u + b.d, a.c + a.u * b.c, a.e + b.e + a.d * b.c⟩⟩
instance instOnePairingGroup : One (njH C) := ⟨⟨1, 0, 0, 0⟩⟩
instance instInvPairingGroup : Inv (njH C) := ⟨fun a => ⟨a.u⁻¹, -(a.d * (a.u⁻¹ : Cˣ)), -((a.u⁻¹ : Cˣ) * a.c), a.d * (a.u⁻¹ : Cˣ) * a.c - a.e⟩⟩
theorem pairingGroup_mul_def (a b : njH C) : a * b = ⟨a.u * b.u, a.d * b.u + b.d, a.c + a.u * b.c, a.e + b.e + a.d * b.c⟩ := rfl
theorem pairingGroup_one_def : (1 : njH C) = ⟨1, 0, 0, 0⟩ := rfl
theorem pairingGroup_inv_def (a : njH C) : a⁻¹ = ⟨a.u⁻¹, -(a.d * (a.u⁻¹ : Cˣ)), -((a.u⁻¹ : Cˣ) * a.c), a.d * (a.u⁻¹ : Cˣ) * a.c - a.e⟩ := rfl
instance njGroup : Group (njH C) := Group.ofLeftAxioms
  (fun a b c => by ext <;> simp only [pairingGroup_mul_def, Units.val_mul] <;> ring) (fun a => by ext <;> simp [pairingGroup_mul_def, pairingGroup_one_def])
  (fun a => by ext <;> simp [pairingGroup_mul_def, pairingGroup_one_def, pairingGroup_inv_def])
def pairingCentralElement (t : C) : njH C := ⟨1, 0, 0, t⟩
theorem pairingCentralElement_mul_comm (a : njH C) (t : C) : pairingCentralElement t * a = a * pairingCentralElement t := by ext <;> simp [pairingGroup_mul_def, pairingCentralElement, add_comm]
theorem mul_pairingCentralElement (a : njH C) (t : C) : a * pairingCentralElement t = ⟨a.u, a.d, a.c, a.e + t⟩ := by ext <;> simp [pairingGroup_mul_def, pairingCentralElement]
theorem prod_ofFn_mul_pairingCentralElement {n : ℕ} (Y : Fin n → njH C) (t : Fin n → C) : (List.ofFn fun i => Y i * pairingCentralElement (t i)).prod = (List.ofFn Y).prod * pairingCentralElement (∑ i, t i) := by
  induction n with
  | zero => simp [pairingCentralElement, ← pairingGroup_one_def]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih, Fin.sum_univ_succ, mul_assoc, mul_assoc, pairingCentralElement_mul_comm, mul_assoc]
    congr 2
    simp [pairingGroup_mul_def, pairingCentralElement, add_comm]
theorem commutator_mul_pairingCentralElement (a b : njH C) (s t : C) : a * pairingCentralElement s * (b * pairingCentralElement t) * (a * pairingCentralElement s)⁻¹ * (b * pairingCentralElement t)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  ext <;> simp only [mul_pairingCentralElement] <;> simp only [pairingGroup_mul_def, pairingGroup_inv_def]; ring
abbrev surfaceGeneratorIndex (g n : ℕ) : Type := Fin g ⊕ Fin g ⊕ Fin (n + 1)
variable {g n : ℕ}
def surfaceRelationWord₂ {G : Type} [Group G] (A : surfaceGeneratorIndex g n → G) : G := rel (A ∘ .inl) (A ∘ .inr ∘ .inl) * (List.ofFn (A ∘ .inr ∘ .inr)).prod
theorem map_surfaceRelationWord₂ {G H : Type} [Group G] [Group H] (f : G →* H) (A : surfaceGeneratorIndex g n → G) : f (surfaceRelationWord₂ A) = surfaceRelationWord₂ (f ∘ A) := by
  rw [surfaceRelationWord₂, map_mul, map_surface_relator₃, map_list_prod, List.map_ofFn]; rfl
theorem surfaceRelationWord_mem {G : Type} [Group G] (K : Subgroup G) {A : surfaceGeneratorIndex g n → G} (h : ∀ i, A i ∈ K) : surfaceRelationWord₂ A ∈ K :=
  map_surfaceRelationWord₂ K.subtype (fun i => ⟨A i, h i⟩) ▸ (surfaceRelationWord₂ fun i => (⟨A i, h i⟩ : K)).2
theorem surfaceRelationWord_mul_pairingCentralElement (A : surfaceGeneratorIndex g n → njH C) (t : surfaceGeneratorIndex g n → C) : surfaceRelationWord₂ (fun i => A i * pairingCentralElement (t i)) = surfaceRelationWord₂ A * pairingCentralElement (∑ k, t (.inr (.inr k))) := by
  rw [surfaceRelationWord₂, surfaceRelationWord₂, mul_assoc, ← prod_ofFn_mul_pairingCentralElement]
  simp only [rel, Function.comp_def, commutator_mul_pairingCentralElement]
def punctureIndicator : surfaceGeneratorIndex g n → C := Sum.elim 0 (Sum.elim 0 1)
def punctureFactor (u : surfaceGeneratorIndex g n → C) (i : surfaceGeneratorIndex g n) : C := 1 - punctureIndicator i + punctureIndicator i * (u i - 1)
def pairingLetter (u : surfaceGeneratorIndex g n → Cˣ) (w μ : surfaceGeneratorIndex g n → C) (i : surfaceGeneratorIndex g n) : njH C := ⟨u i, w i * u i, punctureFactor (fun j => (u j : C)) i * μ i, punctureIndicator i * (w i * u i * μ i)⟩
variable (u : surfaceGeneratorIndex g n → Cˣ) (w μ : surfaceGeneratorIndex g n → C)
theorem corner_pairingLetter_one : (surfaceRelationWord₂ (pairingLetter 1 w μ)).e = ∑ i, (w (.inl i) * μ (.inr (.inl i)) - w (.inr (.inl i)) * μ (.inl i)) + ∑ k, w (.inr (.inr k)) * μ (.inr (.inr k)) := by
  let K : Subgroup (njH C) :=
    { carrier := {a | a.c = 0 ∧ a.e = 0}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := fun {a b} h k => by simp [pairingGroup_mul_def, h.1, h.2, k.1, k.2]
      inv_mem' := fun {a} h => by simp [pairingGroup_inv_def, h.1, h.2] }
  have h1 := prod_ofFn_mul_pairingCentralElement (fun _ => 1) fun i => w (.inl i) * μ (.inr (.inl i)) - w (.inr (.inl i)) * μ (.inl i)
  have h2 := prod_ofFn_mul_pairingCentralElement (fun k => ⟨1, w (.inr (.inr k)), 0, 0⟩) fun k => w (.inr (.inr k)) * μ (.inr (.inr k))
  have h3 : (List.ofFn fun k => (⟨1, w (.inr (.inr k)), 0, 0⟩ : njH C)).prod ∈ K := K.list_prod_mem fun a ha => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    exact ⟨rfl, rfl⟩
  rw [surfaceRelationWord₂, rel, show (List.ofFn _).prod = _ from Eq.trans (by congr 2; ext i <;> simp [pairingGroup_mul_def, pairingGroup_inv_def, pairingLetter, punctureIndicator, punctureFactor, pairingCentralElement, pairingGroup_one_def]; ring) h1,
    show (List.ofFn (pairingLetter 1 w μ ∘ .inr ∘ .inr)).prod = _ from Eq.trans (by congr 2; ext i <;> simp [pairingGroup_mul_def, pairingLetter, punctureIndicator, punctureFactor, pairingCentralElement]) h2]
  rw [List.ofFn_const, List.prod_replicate, one_pow, one_mul, pairingCentralElement_mul_comm, mul_pairingCentralElement, mul_pairingCentralElement, h3.2]
  simp [add_comm]
theorem corner_pairingLetter_coboundary : (surfaceRelationWord₂ (pairingLetter u (fun i => ((u i)⁻¹ : Cˣ) - 1) μ)).c = -(surfaceRelationWord₂ (pairingLetter u (fun i => ((u i)⁻¹ : Cˣ) - 1) μ)).e := by
  let K : Subgroup (njH C) :=
    { carrier := {a | a.d = 1 - a.u ∧ a.e = -a.c}
      one_mem' := by simp [pairingGroup_one_def]
      mul_mem' := fun {a b} h k => by
        simp only [pairingGroup_mul_def, h.1, h.2, k.1, k.2, Set.mem_ofPred_eq, Units.val_mul]; constructor <;> ring
      inv_mem' := fun {a} h => by simp [pairingGroup_inv_def, h.1, h.2, sub_mul] }
  have := surfaceRelationWord_mem K (A := fun i => pairingLetter u (fun i => ((u i)⁻¹ : Cˣ) - 1) μ i * pairingCentralElement ((punctureIndicator i - 1) * μ i)) fun i => by
    rw [mul_pairingCentralElement]
    constructor
    · simp [pairingLetter, sub_mul]
    · simp only [pairingLetter, punctureFactor, sub_mul, Units.inv_mul]; ring
  rw [surfaceRelationWord_mul_pairingCentralElement, mul_pairingCentralElement] at this
  have h := this.2
  simp only [punctureIndicator, Sum.elim_inr, Pi.one_apply, sub_self, zero_mul, Finset.sum_const_zero, add_zero] at h
  rw [h, neg_neg]
theorem last_letter_value_eq {A B : surfaceGeneratorIndex g n → njH C} (h : ∀ i, i ≠ .inr (.inr 0) → A i = B i) (hu : (A (.inr (.inr 0))).u = (B (.inr (.inr 0))).u)
    (hc : (surfaceRelationWord₂ A).c = (surfaceRelationWord₂ B).c) : (A (.inr (.inr 0))).c = (B (.inr (.inr 0))).c := by
  have e1 : A ∘ .inl = B ∘ .inl := funext fun i => h _ (by simp)
  have e2 : A ∘ .inr ∘ .inl = B ∘ .inr ∘ .inl := funext fun i => h _ (by simp)
  have e3 : (fun k : Fin n => (A ∘ .inr ∘ .inr) k.succ) = fun k => (B ∘ .inr ∘ .inr) k.succ := funext fun i => h _ (by simp)
  rw [surfaceRelationWord₂, surfaceRelationWord₂, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, e1, e2, e3] at hc
  simpa [pairingGroup_mul_def, hu] using hc
theorem corner_pairingLetter_bilinear {Λ D : Type} [CommRing Λ] (ev : D → Λ →+* C) (u : D → surfaceGeneratorIndex g n → Cˣ) (s s' : surfaceGeneratorIndex g n → Λ) (hs : ∀ ψ i, ev ψ (s i) = u ψ i ∧ ev ψ (s' i) = ((u ψ i)⁻¹ : Cˣ)) :
    ∃ N : Matrix (surfaceGeneratorIndex g n) (surfaceGeneratorIndex g n) Λ, ∀ ψ w μ, (surfaceRelationWord₂ (pairingLetter (u ψ) w μ)).e = w ⬝ᵥ N.map (ev ψ) *ᵥ μ := by
  have vm : ∀ ψ (a b : surfaceGeneratorIndex g n → Λ) (w μ : surfaceGeneratorIndex g n → C), w ⬝ᵥ (vecMulVec a b).map (ev ψ) *ᵥ μ = (ev ψ ∘ a ⬝ᵥ w) * (ev ψ ∘ b ⬝ᵥ μ) := fun ψ a b w μ => by
    simp only [dotProduct, mulVec, map_apply, vecMulVec_apply, map_mul, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have ln : ∀ ψ (t : Λ) (a b : surfaceGeneratorIndex g n → Λ) (w : surfaceGeneratorIndex g n → C), ev ψ ∘ (t • a + b) ⬝ᵥ w = ev ψ t * (ev ψ ∘ a ⬝ᵥ w) + ev ψ ∘ b ⬝ᵥ w := fun ψ t a b w => by
    simp only [dotProduct, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have z : ∀ ψ, ev ψ ∘ (0 : surfaceGeneratorIndex g n → Λ) = 0 := fun ψ => funext fun _ => map_zero _
  let K : Subgroup (D × (surfaceGeneratorIndex g n → C) × (surfaceGeneratorIndex g n → C) → njH C) :=
    { carrier := {A | ∃ (t t' : Λ) (a b : surfaceGeneratorIndex g n → Λ) (N : Matrix _ _ Λ), ∀ ψ w μ, ((A (ψ, w, μ)).u = ev ψ t ∧ ((A (ψ, w, μ)).u⁻¹ : Cˣ) = ev ψ t') ∧
        (A (ψ, w, μ)).d = ev ψ ∘ a ⬝ᵥ w ∧ (A (ψ, w, μ)).c = ev ψ ∘ b ⬝ᵥ μ ∧ (A (ψ, w, μ)).e = w ⬝ᵥ N.map (ev ψ) *ᵥ μ}
      one_mem' := ⟨1, 1, 0, 0, 0, fun ψ w μ => by simp [pairingGroup_one_def, z]⟩
      mul_mem' := by
        rintro A B ⟨t, t', a, b, N, h⟩ ⟨r, r', a', b', N', k⟩
        refine ⟨t * r, t' * r', r • a + a', t • b' + b, N + N' + vecMulVec a b', fun ψ w μ => ?_⟩
        simp only [Pi.mul_apply, pairingGroup_mul_def, _root_.mul_inv_rev, Units.val_mul, h, k, map_mul, ln, Matrix.map_add _ (map_add (ev ψ)), add_mulVec, dotProduct_add, vm]
        refine ⟨⟨trivial, ?_⟩, ?_, ?_, trivial⟩ <;> ring
      inv_mem' := by
        rintro A ⟨t, t', a, b, N, h⟩
        refine ⟨t', t, (-t') • a + 0, (-t') • b + 0, vecMulVec (t' • a + 0) b - N, fun ψ w μ => ?_⟩
        simp only [Pi.inv_apply, pairingGroup_inv_def, inv_inv, h, map_neg, ln, z, Matrix.map_sub _ (map_sub (ev ψ)), sub_mulVec, dotProduct_sub, vm, zero_dotProduct]
        refine ⟨⟨trivial, trivial⟩, ?_, ?_, ?_⟩ <;> ring }
  have sg : ∀ ψ i (t : Λ) (w : surfaceGeneratorIndex g n → C), ev ψ ∘ Pi.single i t ⬝ᵥ w = ev ψ t * w i := fun ψ i t w => by
    rw [show ev ψ ∘ Pi.single i t = Pi.single i (ev ψ t) from funext fun j => Pi.apply_single (fun _ => ev ψ) (fun _ => map_zero _) i t j, single_dotProduct]
  have he : ∀ ψ (i : surfaceGeneratorIndex g n), ev ψ (punctureIndicator i) = punctureIndicator i := fun ψ i => by rcases i with i | i | i <;> simp [punctureIndicator]
  obtain ⟨_, _, _, _, N, h⟩ := surfaceRelationWord_mem K (A := fun i q => pairingLetter (u q.1) q.2.1 q.2.2 i) fun i =>
    ⟨s i, s' i, Pi.single i (s i), Pi.single i (punctureFactor s i), vecMulVec (Pi.single i (s i)) (Pi.single i (punctureIndicator i)), fun ψ w μ => by
      simp only [pairingLetter, punctureFactor, vm, sg, hs, map_add, map_sub, map_mul, map_one, he]
      refine ⟨⟨trivial, trivial⟩, ?_, trivial, ?_⟩ <;> ring⟩
  refine ⟨N, fun ψ w μ => Eq.trans ?_ (h ψ w μ).2.2.2⟩
  exact (congrArg njH.e (map_surfaceRelationWord₂ (Pi.evalMonoidHom (fun _ : D × (surfaceGeneratorIndex g n → C) × (surfaceGeneratorIndex g n → C) => njH C) (ψ, w, μ)) fun i q => pairingLetter (u q.1) q.2.1 q.2.2 i)).symm
end ProPGrothendieck.HyperbolicCurves
