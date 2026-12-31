import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.EigenvarietyDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {R R' : Type} {v : D.K.Prime} {𝒦 E : PField p} {e : 𝒦.fixingSubgroup ≃ₜ* Dec v}

instance finite_wp : Finite (WildPrime D.K) := (Fld.Lev.finite_primes (F := D.K) ⟨pPlaces p, isLevel_pPlaces _⟩).to_subtype

@[simp] theorem side_side (c : Dec v → Mat n R) : side (side c) = c := by funext g; cases h : up v <;> simp [side, h]
theorem map_side (c : Dec v → Mat n R) (f : R → R') (g) : (side c g).map f = side (fun g => (c g).map f) g := by
  unfold side; split_ifs <;> rfl

section
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [CommRing R]
theorem IsLift.comp {x : G → Mat n R} (h : IsLift x) (e : H ≃ₜ* G) : IsLift fun s => x (e s) := 
  ⟨fun _ _ => by rw [map_mul, h.mul], h.cont.imp fun _ a => ⟨a.1, fun _ => a.2.1 _, fun j t => ((map_continuous e).tendsto t).eventually (a.2.2 j (e t))⟩, fun _ => h.res _⟩
theorem IsLiftQ.comp {x : G → Mat n (PadicAlgCl p)} (h : IsLiftQ x) (e : H →* G) (c : Continuous e) : IsLiftQ fun s => x (e s) :=
  ⟨fun _ _ => by rw [map_mul, h.mul], h.cont.comp c, fun _ => h.res _⟩
theorem IsLift.side {c : Dec v → Mat n R} (h : IsLift c) : IsLift (side c) := by
  unfold EveryFieldAutomorphy.side; split; exact h
  have k : IsCont R fun g => c g⁻¹ := h.cont.imp fun _ a => ⟨a.1, fun _ => a.2.1 _, fun j t => (tendsto_inv t).eventually (a.2.2 j t⁻¹)⟩
  exact ⟨by simp [h.mul], DomainFamilyAlgebra.isCont_mat.2 fun i j => DomainFamilyAlgebra.isCont_mat.1 k j i, fun g i j => by simpa [Matrix.one_apply, eq_comm] using h.res g⁻¹ j i⟩
theorem IsLiftQ.side {c : Dec v → Mat n (PadicAlgCl p)} (h : IsLiftQ c) : IsLiftQ (side c) := by
  unfold EveryFieldAutomorphy.side; split; exact h
  exact ⟨by simp [h.mul], (h.cont.comp continuous_inv).matrix_transpose, fun g i j => by simpa [Matrix.one_apply, eq_comm] using h.res g⁻¹ j i⟩
end

theorem IsPin.resDeg (h : IsPin D e) : resDeg 𝒦 = v.place.resDeg D.K.G := by
  obtain ⟨g, pl, -, -, he⟩ := h
  have iso (s : PadicAbsoluteGaloisGroup₂ p) (x) : ‖s x‖ = ‖x‖ := (spectralNorm_eq_of_equiv s x).symm
  have tr {x y z : PadicAlgCl p} (a : ‖x - y‖ < 1) (b : ‖y - z‖ < 1) : ‖x - z‖ < 1 := by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
  have deg (s : PadicAbsoluteGaloisGroup₂ p) (f) : HasDeg s f ↔ ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖x ^ p ^ f - s⁻¹ x‖ < 1 := (s⁻¹.surjective.forall).trans (by simp [iso])
  obtain ⟨t, ht⟩ : ∃ t : PadicAbsoluteGaloisGroup₂ p, HasDeg t 1 := ⟨_, hasDeg_artinMap (K := ⊥) (u := .mk0 p (NeZero.ne _)) (by simpa using PadicAlgCl.norm_extends p p)⟩
  rw [deg, pow_one] at ht
  have pow (f : ℕ) (x : PadicAlgCl p) (l : ‖x‖ ≤ 1) : ‖x ^ p ^ f - (t ^ f)⁻¹ x‖ < 1 := by
    induction f with
    | zero => simp
    | succ f ih =>
      rw [pow_succ, pow_mul, pow_succ, mul_inv_rev]
      exact tr (ht _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l)) (by rwa [AlgEquiv.mul_apply, ← map_sub, iso])
  have ine (s f) : (D.B.dec g t ^ f)⁻¹ * D.B.dec g s ∈ v.place.I ↔ HasDeg s f := by
    rw [← map_pow, ← map_inv, ← map_mul, ← pl, D.B.dec_mem_I, deg, deg]
    refine (t ^ f)⁻¹.surjective.forall.trans (forall_congr' fun x => ?_)
    rw [iso, pow_zero, pow_one, ← AlgEquiv.mul_apply, ← mul_inv_rev, mul_inv_cancel_left]
    exact forall_congr' fun l => ⟨tr (pow f x l), tr ((norm_sub_rev ..).trans_lt (pow f x l))⟩
  have frob : v.place.IsFrobQ (D.B.dec g t) := by
    obtain ⟨a, ea, ha⟩ := D.B.dec₀_spec t
    refine ⟨g⁻¹, fun _ => D.B.v₀, fun _ => a, pl.symm, fun _ x => D.B.mem_v₀.2 ?_, ?_⟩
    · have k : D.B.j (a⁻¹ • x : AlgebraicIntegers₃) = t⁻¹ (D.B.j x) := t.injective ((ha (a⁻¹ x)).symm.trans (by simp))
      rw [D.B.v₀_eq, D.B.toZ.char_inducedPlace]
      change ‖D.B.j (((a⁻¹ • x : AlgebraicIntegers₃) : Qb) - (x : Qb) ^ p)‖ < 1
      rw [map_sub, k, norm_sub_rev]
      rw [map_pow]; exact ht _ (DomainFamilyAlgebra.integral_iff.1 (map_isIntegral_int D.B.j x.2).tower_top)
    · convert v.place.I.one_mem; rw [inv_mul_eq_one, inv_inv]; exact congrArg (g⁻¹ * · * g) ea.symm
  have key (f) : v.place.resDeg D.K.G ∣ f ↔ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f := by
    refine (Place.Aux.resDeg_dvd_iff frob _ f).trans ⟨fun ⟨y, m, i⟩ => ?_, fun ⟨s, m, d⟩ => ⟨_, (e ⟨s, m⟩).1.2, by rwa [he, ine]⟩⟩
    obtain ⟨s, q⟩ := e.surjective ⟨⟨y, m⟩, (mul_mem_cancel_left (inv_mem (pow_mem (Place.Aux.frob_mem frob) f))).1 (v.place.I_le_D i)⟩
    exact ⟨s, s.2, by rwa [← ine, ← he, q]⟩
  exact IsLeast.csInf_eq ⟨⟨Place.resDeg_pos _ _, (key _).1 dvd_rfl⟩, fun f h => Nat.le_of_dvd h.1 ((key f).2 h.2)⟩

theorem IsPin.isOrd (h : IsPin D e) {c : Dec v → Mat (2 * D.b) (PadicAlgCl p)} (hc : IsTriQ c)
    (wt : ∀ g : Dec v, g.1.1 ∈ v.place.I → ∀ i, side c g i i = toQ (D.K.ε g.1) ^ D.h i) : IsOrd D.toConst fun s => side c (e s) := by
  obtain ⟨g, pl, -, -, he⟩ := h
  refine ⟨hc.toIsLiftQ.side.comp e.toMonoidHom (map_continuous e), fun s i k l => ?_, fun s d i => ?_⟩
  · unfold side; split_ifs with u <;> exact hc.tri _ _ _ (by simpa [Out, u])
  · rw [wt _ (by rwa [he, ← pl, D.B.dec_mem_I]), show D.K.ε (e s).1 = epsL s.1 from (congrArg (eps p) (he s)).trans D.B.eps_dec]

theorem IsTriQ.const {c : Dec v → Mat n (PadicAlgCl p)} (hc : IsTriQ c) (hE : ∀ g i k, c g i k ∈ E) (B : Dom E) :
    ∃ o : Dec v → Mat n B, IsLift o ∧ (∀ i, RankInduction₂.IsChar (o · i i) ∧ ∀ g, ¬ IsUnit (o g i i - 1)) ∧ ∀ (b : B.Pt) g, (o g).map b.f = c g := by
  have := B.fd
  obtain ⟨r, l, q⟩ := hc.toIsLiftQ.int hE
  have l := l.map (algebraMap _ B) inferInstance
  have q' (g i k) : (r g i k).1 = c g i k := congrFun₂ (q g) i k
  have z (g i k) (o : Out (up v) i k) : r g i k = 0 := Subtype.ext ((q' ..).trans (hc.tri g i k o))
  refine ⟨_, l, fun i => ⟨⟨fun g h => ?_, DomainFamilyAlgebra.isCont_mat.1 l.cont i i, fun g t => ?_⟩, fun g => by simpa using l.res g i i⟩, fun b g => Matrix.ext fun i k => (b.lin _).trans (q' ..)⟩
  · rw [l.mul, Matrix.mul_apply]
    refine Fintype.sum_eq_single i fun k ne => ?_
    obtain o | o : Out (up v) i k ∨ Out (up v) k i := by unfold Out; split <;> omega
    all_goals simp [z _ _ _ o]
  · simp [show r g i i = 1 from Subtype.ext ((q' ..).trans (hc.tors g t i))]

instance compact_dec : CompactSpace (Dec v) := isCompact_iff_compactSpace.1 (v.place.isClosed_D.preimage (continuous_subtype_val (p := (· ∈ D.K.G)))).isCompact

end ArtinAllFields.EF.EveryFieldAutomorphy
