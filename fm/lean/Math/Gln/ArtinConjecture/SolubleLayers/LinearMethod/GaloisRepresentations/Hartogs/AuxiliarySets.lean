import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ArcCharacters
namespace ArtinSoluble.L.Rep.HartogsAlgebra
open ArtinSoluble.Aux ArtinSoluble.Aux.AuxiliaryPrimeExistence₃ DiscreteCohomology Dual Fix.AA
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T U Q : Set (Place p)} {v w : Place p}

def Off (T : Set (Place p)) (v : Place p) (a : Cl K.toSubgroup U →ₜ* Multiplicative ℤ_[p]) : Prop :=
  ∀ w ∈ T, w ∉ v.prime K → ∀ g ∈ w.D, a (cl _ _ g) = 1

variable (K) in
structure Spare (U T : Set (Place p)) : Prop where
  frob : ∀ v ∈ T, ∀ φ, v.IsFrob K φ → ∃ a : Cl K.toSubgroup U →ₜ* _, Off T v a ∧ a (cl _ _ φ) = .ofAdd 1 ∧ ∀ g ∈ v.I, a (cl _ _ g) = 1
  tau : ∀ q : Marked p, q.IsDeep K → q.w ∈ U → ∃ a : Cl K.toSubgroup U →ₜ* _, Off T q.w a ∧ a (cl _ _ q.τ) = .ofAdd 1

theorem Spare.anti (h : Spare K U T) (le : S ⊆ T) : Spare K U S :=
  ⟨fun v m φ f => (h.1 v (le m) φ f).imp fun _ => .imp_left fun o w m => o w (le m),
    fun q d m => (h.2 q d m).imp fun _ => .imp_left fun o w m => o w (le m)⟩

theorem prime_iff (h : IsStable K S) (m : w ∈ v.prime K) : w ∈ S ↔ v ∈ S := let ⟨_, g, e⟩ := m; e ▸ h.smul_mem_iff g

theorem descend (F : K.toSubgroup →ₜ* Multiplicative ℤ_[p]) (hQ : Q ⊆ U) (hU : IsStable K U)
    (h1 : v ∈ U ∨ ∀ x : K.toSubgroup, ↑x ∈ v.I → F x = 1)
    (h2 : ∀ w ∈ T, w ∉ v.prime K → ∀ x : K.toSubgroup, ↑x ∈ w.D → F x = 1)
    (h3 : ∀ w ∉ T ∪ Q, w ∉ v.prime K → ∀ x : K.toSubgroup, ↑x ∈ w.I → F x = 1) :
    ∃ a : Cl K.toSubgroup U →ₜ* _, Off T v a ∧ ∀ x (hx : x ∈ K.toSubgroup), a (cl _ _ x) = F ⟨x, hx⟩ := by
  obtain ⟨a, e⟩ := exists_cl (S := U) F fun w n => by
    by_cases m : w ∈ v.prime K
    · exact unram_of_mem_prime F m (h1.resolve_left ((prime_iff hU m).not.1 n))
    by_cases t : w ∈ T
    exacts [fun x i => h2 w t m x (w.I_le_D i), h3 w (not_or_intro t fun h => n (hQ h)) m]
  refine ⟨a, fun w t n g d => ?_, e⟩
  by_cases k : g ∈ K.toSubgroup
  · exact (e g k).trans (h2 w t n _ d)
  · rw [cl, dif_neg k, map_one]

variable (hp : p ≠ 2) (hK : TotallyComplex K.toSubgroup) (hT : IsLevel K T)
include hp hK hT

theorem exists_half {𝒜} (h𝒜 : Rich K 𝒜) : ∃ Q, IsAux K T 𝒜 Q ∧ (∀ w ∈ Q, w.IsDeep K) ∧ ∀ U, IsStable K U → Q ⊆ U →
    ∀ q : Marked p, q.IsDeep K → q.w ∈ U → q.w ∉ T ∪ Q → ∃ a : Cl K.toSubgroup U →ₜ* _, Off T q.w a ∧ a (cl _ _ q.τ) = .ofAdd 1 := by
  obtain ⟨Q, hQ, hd, hk⟩ := exists_kills hT h𝒜
  refine ⟨Q, hQ, hd, fun U hU QU q hq qU n => ?_⟩
  obtain ⟨k, v, hv⟩ := hT.toIsPrimeSet.exists_reps
  have hu : IsReps K (q.w.prime K) fun _ : Unit => q.w := ⟨fun _ => Place.mem_prime_self _ _, fun w hw => ⟨(), hw⟩, fun _ _ _ _ _ => rfl⟩
  obtain ⟨f, hf⟩ := exists_tau_char hq
  obtain ⟨F, h1, h2⟩ := extend_padic hp hK (hT.union (q.w.isPrimeSet_prime _)) hQ.primeSet
    (.union_left hQ.disjoint (Set.disjoint_left.2 fun _ m h => n (.inr ((prime_iff hQ.primeSet.stable m).1 h))))
    (reps_sum hv hu hT.stable (Set.disjoint_right.2 fun _ m h => n (.inl ((prime_iff hT.stable m).1 h))))
    (Sum.elim (fun _ => .univ) fun _ => q.w.I) 1 (fun n h hh hB ho => hk n h ⟨hh.1, fun w hw x hx => by
      have hwp : w ∉ pPlaces p := fun e => hw (hT.pPlaces_subset e)
      by_cases hwq : w ∈ q.w.prime K
      · obtain ⟨g, hg, rfl⟩ := hwq
        lift g to K.toSubgroup using hg
        have e := mu_cocycle hh.1 g (g⁻¹ * x * g)
        rw [unram_of_orth hp hq (Z1_anti le_top hh.1) (ho (.inr ())) (g⁻¹ * x * g) (Place.mem_I_smul.1 hx),
          show g * (g⁻¹ * x * g) = x * g by group, mu_cocycle hh.1] at e
        simpa [epsMod_apply, Place.eps_eq_one_of_mem_I hwp hx] using e
      · exact hh.2 w (not_or_intro hw hwq) x hx⟩ hB) (Sum.rec (fun _ => 1) fun _ => f)
  simp only [pow_one] at h1
  obtain ⟨a, o, e⟩ := descend (T := T) F QU hU (.inl qU) (fun w t _ x d => by
    obtain ⟨i, g, hg, rfl⟩ := hv.surj w t
    have := h1 (.inl i) ((⟨g, hg⟩ : K.toSubgroup)⁻¹ * x * (⟨g, hg⟩ : K.toSubgroup)) (Place.mem_D_smul.1 d) trivial
    rwa [map_mul, map_mul, map_inv, inv_mul_cancel_comm] at this) fun w a b => h2 w (by simp only [Set.mem_union] at a ⊢; tauto)
  have hτ := hq.isTau.1
  exact ⟨a, o, (e _ hτ.2).trans ((h1 (.inr ()) ⟨q.τ, hτ.2⟩ (q.w.I_le_D hτ.1) hτ.1).trans (hf _))⟩

theorem exists_spare {𝒞 : Set (Cl K.toSubgroup S)} (le : S ⊆ T)
    (rich : ∀ g : K.toSubgroup, ∃ a : K.toSubgroup, eps p a = 1 ∧ toCl _ S a ∈ 𝒞 ∧ toCl _ S (g * a) ∈ 𝒞) :
    ∃ Q, IsPrimeSet K Q ∧ (∀ w ∈ Q, w ∉ T ∧ Nice 𝒞 w) ∧ ∀ U, IsStable K U → Q ⊆ U → Spare K U T := by
  have r : Rich K (cl K S ⁻¹' 𝒞) := .of_mul fun g hg => by
    obtain ⟨a, ε, h⟩ := rich ⟨g, hg.1⟩
    simp only [← cl_coe] at h; exact ⟨a, ⟨a.2, ε⟩, h⟩
  have nice {T' Q w} (s : T ⊆ T') (aux : IsAux K T' (cl K S ⁻¹' 𝒞) Q) (d : ∀ w ∈ Q, w.IsDeep K) (m : w ∈ Q) : w ∉ T ∧ Nice 𝒞 w := by
    obtain ⟨φ, f⟩ := w.exists_isFrob K
    obtain ⟨a, ha, -, e⟩ := aux.cl_frob m f
    exact ⟨fun t => aux.disjoint.notMem_of_mem_right m (s t), d w m, ⟨φ, f.mem⟩, f, by rwa [← cl_coe, e S (le.trans s)]⟩
  obtain ⟨Q, aux, d, new⟩ := exists_half hp hK hT r
  obtain ⟨Q', aux', d', onto⟩ := exists_onto hp hK (hT.union aux.primeSet) r
  refine ⟨Q ∪ Q', aux.primeSet.union aux'.primeSet, fun w m => m.elim (nice subset_rfl aux d) (nice Set.subset_union_left aux' d'), fun U hU sub => ?_⟩
  rw [Set.union_subset_iff] at sub
  have old {v} (m : v ∈ T ∪ Q) (f : ↥(v.D ⊓ K) →ₜ* Multiplicative ℤ_[p]) (h : v ∈ U ∨ ∀ x : ↥(v.D ⊓ K), ↑x ∈ v.I → f x = 1) :
      ∃ a : Cl K.toSubgroup U →ₜ* _, Off T v a ∧ ∀ x hx, a (cl _ _ x) = f ⟨x, hx⟩ := by
    obtain ⟨F, f1, f2, f3⟩ := onto (fun _ : Unit => v) (fun _ => m) (by simp) fun _ => f
    obtain ⟨a, o, e⟩ := descend F sub.2 hU (h.imp_right fun h x i => (f1 () x (v.I_le_D i)).trans (h _ i)) (fun w a b => f2 w a fun _ => b) fun w a _ => f3 w a
    exact ⟨a, fun w t => o w (.inl t), fun x hx => (e x hx.2).trans (f1 () _ hx.1)⟩
  refine ⟨fun v m φ fr => ?_, fun q hq m => ?_⟩
  · obtain ⟨f, f0, f1⟩ := v.exists_unramChar K
    obtain ⟨a, o, e⟩ := old (.inl m) f (.inr f0)
    refine ⟨a, o, (e φ ⟨fr.mem_D, fr.mem⟩).trans (f1 _ fr), fun g i => ?_⟩
    by_cases k : g ∈ K.toSubgroup
    · exact (e g ⟨v.I_le_D i, k⟩).trans (f0 _ i)
    · rw [cl, dif_neg k, map_one]
  refine (em _).elim (fun t => ?_) (new U hU sub.1 q hq m)
  obtain ⟨f, hf⟩ := exists_tau_char hq
  obtain ⟨a, o, e⟩ := old t f (.inl m)
  exact ⟨a, o, (e _ ⟨q.w.I_le_D hq.isTau.1.1, hq.isTau.1.2⟩).trans (hf _)⟩

end ArtinSoluble.L.Rep.HartogsAlgebra
