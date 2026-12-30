import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Smo
open ArtinSoluble Gal RankInduction₂
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {H : Subgroup (𝔾 p)} {G Q : Type} [Group G] [Group Q]
  [MulDistribMulAction (𝔾 p) G] [MulDistribMulAction (𝔾 p) Q] {u v : WildPrime D.K} {g γ : 𝔾 p}

variable (D) in
theorem exists_wp {w : Place p} (h : w ∈ pPlaces p) : ∃ u : WildPrime D.K, ∃ g ∈ D.K.G, g • w = u.1.place :=
  ⟨⟨D.K.prime w, by rwa [Wild, ← D.K.mover_smul, Place.smul_mem_pPlaces]⟩, _, D.K.mover_mem w, D.K.mover_smul w⟩

theorem wp_ext (m : g ∈ D.K.G) (e : g • u.1.place = v.1.place) : u = v :=
  Subtype.ext (by simpa using (D.K.prime_eq_iff.2 ⟨g, m, e⟩).symm)

theorem carry_spec (v : WildPrime D.K) : carry D v ∈ D.F ∧ carry D v • (base D v).1.place = v.1.place := by
  obtain ⟨a, ha, P⟩ : ∃ a ∈ D.F, a • v.1.place ∈ D.E.P := (D.E.P_union_Pbar_eq_pPlaces.ge v.2).elim (fun h => ⟨1, one_mem _, by simpa using h⟩)
    fun h => ⟨_, D.c_mem, (D.E.smul_mem_P fun h => D.c_notMem ⟨D.c_mem, h⟩).2 h⟩
  obtain ⟨u, b, hb, e⟩ := exists_wp D (D.E.P_subset P)
  obtain ⟨-, g, m, e⟩ : up (base D v).1 ∧ (base D v).1.place ∈ v.1.place.prime D.F :=
    Classical.epsilon_spec (p := fun u : WildPrime D.K => up u.1 ∧ u.1.place ∈ v.1.place.prime D.F)
      ⟨u, decide_eq_true (e ▸ (D.E.isPrimeSet_P (K := D.K.G) D.K.le).1 b hb _ P), b * a, D.F.mul_mem (D.K_le_F hb) ha, (mul_smul ..).trans e⟩
  unfold carry
  split_ifs with h
  · simp [h]
  exact Classical.epsilon_spec (p := fun g => g ∈ D.F ∧ g • (base D v).1.place = v.1.place) ⟨g⁻¹, D.F.inv_mem m, inv_smul_eq_iff.2 e.symm⟩

theorem base_eq (m : g ∈ D.F) (e : g • u.1.place = v.1.place) : base D u = base D v := by
  unfold base; rw [Place.prime_eq_of_mem (K := D.F) (v := v.1.place) (w := u.1.place) ⟨g, m, e⟩]

theorem base_base (v : WildPrime D.K) : base D (base D v) = base D v := base_eq (carry_spec v).1 (carry_spec v).2

theorem mem_K (v : WildPrime D.K) (d : g ∈ v.1.place.D) (m : g ∈ D.F) : g ∈ D.K.G := D.L_le_K (D.split v.2 ⟨d, m⟩)

theorem exists_conj (m : γ ∈ D.F) (e : γ • u.1.place = v.1.place) (h : Dec u.1) : ∃ g : Dec v.1, g.1.1 = γ * h.1.1 * γ⁻¹ :=
  have d : γ * h.1.1 * γ⁻¹ ∈ v.1.place.D := e ▸ Place.conj_mem_D_smul.2 h.2
  ⟨⟨⟨_, mem_K v d (mul_mem (mul_mem m (D.K_le_F h.1.2)) (inv_mem m))⟩, d⟩, rfl⟩

variable (H) in
def Linked (c : ∀ v : WildPrime D.K, Dec v.1 →* G) : Prop :=
  ∀ v, carry D v ∈ H → ∀ (g : Dec v.1) (h : Dec (base D v).1), g.1.1 * carry D v = carry D v * h.1.1 → c v g = carry D v • c _ h

variable (H S) in
structure GroupValuedSolution (c : ∀ v : WildPrime D.K, Dec v.1 → G) (r : 𝔾 p → G) (j : WildPrime D.K → G) : Prop where
  junk : ∀ g, g ∉ H ∨ g = 1 ∨ g = complexConjugation p → r g = 1
  mul : ∀ g ∈ H, ∀ h ∈ H, r (g * h) = r g * g • r h
  unr : ∀ g ∈ inertiaOff D.K.G S.set, r g = 1
  frame : ∀ (v : WildPrime D.K) (g : Dec v.1), r g.1 * j v = j v * c v g
  j_link : ∀ v, carry D v ∈ H → j v = r (carry D v) * carry D v • j (base D v)

theorem GroupValuedSolution.map {c r j} (h : GroupValuedSolution (G := G) S H c r j) (q : G →* Q) (e : ∀ (g : 𝔾 p) x, q (g • x) = g • q x) :
    GroupValuedSolution S H (fun v g => q (c v g)) (fun g => q (r g)) fun v => q (j v) :=
  ⟨fun g m => by simp [h.junk g m], fun a x b y => by simp [h.mul a x b y, e], fun g m => by simp [h.unr g m],
    fun v g => by simp only [← map_mul, h.frame], fun v m => by simp [h.j_link v m, e]⟩

theorem GroupValuedSolution.prod {c r j c' r' j'} (h : GroupValuedSolution (G := G) S H c r j) (k : GroupValuedSolution (G := Q) S H c' r' j') :
    GroupValuedSolution S H (fun v g => (c v g, c' v g)) (fun g => (r g, r' g)) fun v => (j v, j' v) :=
  ⟨fun g m => Prod.ext (h.1 g m) (k.1 g m), fun a x b y => Prod.ext (h.2 a x b y) (k.2 a x b y), fun g m => Prod.ext (h.3 g m) (k.3 g m),
    fun g m => Prod.ext (h.4 g m) (k.4 g m), fun g m => Prod.ext (h.5 g m) (k.5 g m)⟩

theorem exists_quot (N : Subgroup G) (n : N.Normal) (st : ∀ g : 𝔾 p, ∀ x ∈ N, g • x ∈ N) :
    ∃ (Q : Type) (_ : Group Q) (_ : MulDistribMulAction (𝔾 p) Q) (q : G →* Q), (∀ (g : 𝔾 p) x, q (g • x) = g • q x) ∧ ∀ x, q x = 1 ↔ x ∈ N :=
  letI : SMul (𝔾 p) (G ⧸ N) := ⟨fun g => QuotientGroup.map N N (MulDistribMulAction.toMonoidHom G g) (st g)⟩
  ⟨G ⧸ N, inferInstance, Function.Surjective.mulDistribMulAction (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) fun _ _ => rfl,
    QuotientGroup.mk' N, fun _ _ => rfl, QuotientGroup.eq_one_iff⟩

end ArtinAllFields.EF.LocalAtP.Smo
