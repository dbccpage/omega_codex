import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.InertialType
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation
namespace df1
variable {a : ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l}

def cjR {B : Type} [CommRing B] (β : GL (Fin a) B) :
    Matrix (Fin a) (Fin a) B →+* Matrix (Fin a) (Fin a) B where
  toFun X := β⁻¹.val * X * β.val
  map_one' := by simp
  map_mul' X Y := by simp only [mul_assoc, Units.mul_inv_cancel_left]
  map_zero' := by simp
  map_add' X Y := by simp [mul_add, add_mul]

noncomputable def Phi {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) (β : GL (Fin a) B.R) :
    Matrix (Fin a) (Fin a) A.R →+* Matrix (Fin a) (Fin a) B.R :=
  (cjR β).comp (f : A.R →+* B.R).mapMatrix

variable {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) (β : GL (Fin a) B.R)

theorem Phi_apply (X : Matrix (Fin a) (Fin a) A.R) :
    Phi f β X = β⁻¹.val * (f : A.R →+* B.R).mapMatrix X * β.val := rfl

theorem Phi_smul (x : A.R) (X : Matrix (Fin a) (Fin a) A.R) : Phi f β (x • X) = f x • Phi f β X := by
  rw [Phi_apply, Phi_apply]
  have : (f : A.R →+* B.R).mapMatrix (x • X) = f x • (f : A.R →+* B.R).mapMatrix X := by ext i j; simp
  rw [this, Matrix.mul_smul, Matrix.smul_mul]

theorem Phi_alg (α : OE E) :
    Phi f β (algebraMap (OE E) (Matrix (Fin a) (Fin a) A.R) α) = algebraMap (OE E) _ α := by
  have h : (f : A.R →+* B.R).mapMatrix (algebraMap (OE E) (Matrix (Fin a) (Fin a) A.R) α) =
      algebraMap (OE E) _ α := by
    ext i j; by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
  rw [Phi_apply, h, ← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]

theorem entriesMemIdeal_pow_Phi {N : ℕ} {X : Matrix (Fin a) (Fin a) A.R} (h : EntriesMemIdeal₂ (maximalIdeal A.R ^ N) X) :
    EntriesMemIdeal₂ (maximalIdeal B.R ^ N) (Phi f β X) := by
  rw [Phi_apply]
  refine (EntriesMemIdeal₂.mul_right _ (EntriesMemIdeal₂.mul_left _ fun i j => ?_))
  have h1 : Ideal.map (f : A.R →+* B.R) (maximalIdeal A.R) ≤ maximalIdeal B.R :=
    Ideal.map_le_iff_le_comap.2 fun x hx => map_max f hx
  have := Ideal.mem_map_of_mem (f : A.R →+* B.R) (h i j)
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono h1 N this

theorem entriesMemIdeal_maximalIdeal_Phi {X : Matrix (Fin a) (Fin a) A.R} (h : EntriesMemIdeal₂ (maximalIdeal A.R) X) :
    EntriesMemIdeal₂ (maximalIdeal B.R) (Phi f β X) := by
  have := entriesMemIdeal_pow_Phi f β (N := 1) (by rwa [pow_one])
  rwa [pow_one] at this

variable {L : Fld} {r : Rep a A.R} {r' : Rep a B.R}

theorem eq_inv_mul_push_mul (h : ∀ g ∈ Gal L, push (f : A.R →+* B.R) r g = cj β r' g) {g : G} (hg : g ∈ Gal L) :
    r' g = β⁻¹ * push (f : A.R →+* B.R) r g * β := by
  rw [h g hg, cj]; group

theorem val_eq_Phi_of_push_eq_cj (h : ∀ g ∈ Gal L, push (f : A.R →+* B.R) r g = cj β r' g) {g : G} (hg : g ∈ Gal L) :
    (r' g).val = Phi f β (r g).val := by
  rw [eq_inv_mul_push_mul f β h hg, Units.val_mul, Units.val_mul]; rfl

theorem tw_tr {P : Ideal Zb} {φ : G} {α : OE E} {e : Matrix (Fin a) (Fin a) A.R} {ψ : G → A.R}
    (hTW : IsTaylorWilesCondition L P φ α A r e ψ) (hφ : φ ∈ Gal L)
    (h : ∀ g ∈ Gal L, push (f : A.R →+* B.R) r g = cj β r' g) :
    IsTaylorWilesCondition L P φ α B r' (Phi f β e) (fun g => f (ψ g)) where
  idem := by rw [← map_mul, hTW.idem]
  comm g hg := by rw [val_eq_Phi_of_push_eq_cj f β h hg.2, ← map_mul, hTW.comm g hg, map_mul]
  ine g hg := by rw [val_eq_Phi_of_push_eq_cj f β h hg.2, hTW.ine g hg, map_add, map_sub, map_one, Phi_smul]
  red := by
    rw [val_eq_Phi_of_push_eq_cj f β h hφ, ← Phi_alg f β, ← map_sub, ← map_mul]; exact entriesMemIdeal_maximalIdeal_Phi f β hTW.red
  unit := by
    rw [val_eq_Phi_of_push_eq_cj f β h hφ, ← Phi_alg f β, ← map_sub, ← map_one (Phi f β), ← map_sub, ← map_mul,
      ← map_add]
    exact hTW.unit.map _

theorem one_map {β : GL (Fin a) B.R} (hβ : One B β) : Matrix.GeneralLinearGroup.map (rr B) β = 1 := by
  ext i j
  have := hβ i j
  rw [← ker_residueMap, RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero] at this
  by_cases hij : i = j <;> simpa [Matrix.one_apply, hij] using this

theorem lift_tr {ρb : Rep a (kl l)} (hL : IsLift E (Gal L) ρb (maximalIdeal A.R) r) (hβ : One B β)
    (h : ∀ g ∈ Gal L, push (f : A.R →+* B.R) r g = cj β r' g) :
    IsLift E (Gal L) ρb (maximalIdeal B.R) r' where
  hom x hx y hy := by
    rw [eq_inv_mul_push_mul f β h ((Gal L).mul_mem hx hy), eq_inv_mul_push_mul f β h hx, eq_inv_mul_push_mul f β h hy,
      IsHom.push _ hL.hom x hx y hy]; group
  cont N := by
    obtain ⟨U, hU, hU'⟩ := hL.cont N
    refine ⟨U, hU, fun g hg hgL => ?_⟩
    have := entriesMemIdeal_pow_Phi f β (hU' g hg hgL)
    rwa [map_sub, map_one, ← val_eq_Phi_of_push_eq_cj f β h hgL] at this
  red g hg := by
    refine (red_iff B _ _).2 ?_
    have e1 : Matrix.GeneralLinearGroup.map (rr B) (push (f : A.R →+* B.R) r g) =
        Matrix.GeneralLinearGroup.map (rr A) (r g) := by ext i j; exact residueMap_algHom₂ f _
    rw [eq_inv_mul_push_mul f β h hg, map_mul, map_mul, map_inv, one_map hβ, e1, inv_one, one_mul, mul_one]
    exact red_eq hL hg
end df1
end PolarisedDeformation
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation
namespace df1
variable {a : ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem hom_pow {H : Subgroup G} {A : Type} [CommRing A] {r : Rep a A} (h : IsHom H r) {g : G}
    (hg : g ∈ H) (n : ℕ) : r (g ^ n) = r g ^ n := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [pow_succ, h _ (pow_mem hg n) _ hg, ih, pow_succ]

theorem comm_loc {F L : Fld} {P : Ideal Zb} {φ : G} {ρb : Rep a (kl l)} {A : CompleteNoetherianLocalAlgebra E} {r : Rep a A.R}
    (fd : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hF : IsFrob F P φ) (hLF : Gal L ≤ Gal F)
    (hs : loc F P ≤ Gal L) (hL : IsLift E (Gal L) ρb (maximalIdeal A.R) r)
    (hU : ∀ g ∈ Ine P ⊓ Gal L, r g = 1) {g : G} (hg : g ∈ loc L P) :
    Commute (r φ).val (r g).val := by
  have hφL : φ ∈ Gal L := hs (frob_loc fd hP hF)
  show _ = _
  rw [← sub_eq_zero]; apply EntriesMemIdeal₂.eq_zero A; intro n
  obtain ⟨U, hU1, hU2⟩ := hL.cont n
  obtain ⟨N, hN, hNU⟩ := nhds_Gal hU1
  obtain ⟨k, σ, u, hσ, hu, huN, rfl⟩ := (LocalLiftingRing.unr F P φ fd hP hF).1 N hN g ⟨hg.1, hLF hg.2⟩
  have hσL : σ ∈ Gal L := hs (mem_loc_of_mem_inertia_inf_gal hσ)
  have huL : u ∈ Gal L := hs hu
  have hD : EntriesMemIdeal₂ (maximalIdeal A.R ^ n) ((r u).val - 1) := hU2 u (hNU huN) huL
  have e1 : (r (σ * φ ^ k * u)).val = (r φ).val ^ k * (1 + ((r u).val - 1)) := by
    rw [hL.hom _ ((Gal L).mul_mem hσL (pow_mem hφL k)) _ huL, hL.hom _ hσL _ (pow_mem hφL k),
      hU σ ⟨hσ.1, hσL⟩, hom_pow hL.hom hφL, one_mul, Units.val_mul, Units.val_pow_eq_pow_val]
    congr 1; abel
  rw [e1]
  set M := (r φ).val
  set D := (r u).val - 1
  have c : M * M ^ k = M ^ k * M := (Commute.self_pow M k).eq
  have : M * (M ^ k * (1 + D)) - M ^ k * (1 + D) * M = M * M ^ k * D - M ^ k * D * M := by
    calc M * (M ^ k * (1 + D)) - M ^ k * (1 + D) * M
        = M * M ^ k + M * M ^ k * D - M ^ k * M - M ^ k * D * M := by noncomm_ring
      _ = M * M ^ k * D - M ^ k * D * M := by rw [c]; abel
  rw [this]
  exact (hD.mul_left _).sub ((hD.mul_left _).mul_right _)

theorem psi_eq {R : Type} [CommRing R] {e : Matrix (Fin a) (Fin a) R} {x y : R}
    (he : ∃ i j, IsUnit (e i j)) (h : 1 - e + x • e = 1 - e + y • e) : x = y := by
  obtain ⟨i, j, hu⟩ := he
  have := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_right_inj] at this
  exact hu.mul_left_injective this
end df1
end PolarisedDeformation
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation
namespace df1
variable {a : ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem gal_le {F L : Fld} (h : CM F L) : Gal L ≤ Gal F := IntermediateField.fixingSubgroup_antitone h.le

theorem conj_mem {F L : Fld} (h : CM F L) {s g : G} (hs : s ∈ Gal F) (hs' : s ∉ Gal L)
    (hg : g ∈ Gal L) : s * g * s⁻¹ ∈ Gal L :=
  h.two _ ((Gal F).mul_mem hs (gal_le h hg)) _ ((Gal F).inv_mem hs)
    (fun h' => hs' (by simpa using (Gal L).mul_mem h' ((Gal L).inv_mem hg)))
    (fun h' => hs' (by simpa using (Gal L).inv_mem h'))

theorem tr_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (X : Matrix (Fin a) (Fin a) R) :
    (f.mapMatrix X).trace = f X.trace := by simp [Matrix.trace, map_sum]

variable {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} {q N : ℕ} {Q : TaylorWilesData₂ E q}

theorem phi_loc (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) (i : Fin q) : Q.φ i ∈ loc L (Q.P i) :=
  ⟨(frob_loc hR.cm.tr.1 (hQ.max i) (hQ.frob i)).1,
    (hQ.split i (frob_loc hR.cm.tr.1 (hQ.max i) (hQ.frob i))).1⟩

theorem tw_ne (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) (i : Fin q) {A : CompleteNoetherianLocalAlgebra E} {r : Rep a A.R}
    {e : Matrix (Fin a) (Fin a) A.R} {ψ : G → A.R} (hL : IsLift E (Gal L) ρb (maximalIdeal A.R) r)
    (hT : IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e ψ) : ∃ i j, IsUnit (e i j) :=
  ne_e A (r (Q.φ i)).val e (ρb (Q.φ i)) (congrArg Units.val (red_eq hL (phi_loc hR hQ i).2)) (Q.α i)
    (hQ.eig i) hT.unit

theorem tw_uniq (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) (i : Fin q) {A : CompleteNoetherianLocalAlgebra E} {r : Rep a A.R}
    {e e' : Matrix (Fin a) (Fin a) A.R} {ψ ψ' : G → A.R} (h1 : IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e ψ)
    (h2 : IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e' ψ') : e = e' :=
  uniq_e A h1.idem h2.idem
    (Commute.sub_left (h1.comm _ (phi_loc hR hQ i)) (Algebra.commute_algebraMap_left _ _))
    (Commute.sub_left (h2.comm _ (phi_loc hR hQ i)) (Algebra.commute_algebraMap_left _ _))
    h1.red h2.red h1.unit h2.unit

end df1

open df1 in
theorem D.tWb : D.TWb := fun l a _ E F L T ρb q N Q A r hR hQ => by
  have fd := hR.cm.tr.1
  have hLF := gal_le hR.cm
  have hφ := phi_loc hR hQ
  refine ⟨fun hG => ?_, fun hG => ?_⟩
  · have hb : ∀ (B : CompleteNoetherianLocalAlgebra E) (f : A.R →ₐ[OE E] B.R) (β : GL (Fin a) B.R) (r' : Rep a B.R), One B β →
        (∀ g ∈ Gal L, push (f : A.R →+* B.R) r g = cj β r' g) → PolarisedTaylorWilesLift F L T ρb Q B r' :=
      fun B f β r' hβ h => {
        lift := lift_tr f β hG.lift hβ h
        pol := fun s hs hs' g hg => by
          have := congrArg f (hG.pol s hs hs' g hg)
          rw [map_mul, map_pow, AlgHom.commutes] at this
          rw [val_eq_Phi_of_push_eq_cj f β h (conj_mem hR.cm hs hs' hg), val_eq_Phi_of_push_eq_cj f β h ((Gal L).inv_mem hg), Phi_apply,
            Phi_apply, Matrix.trace_units_conj', Matrix.trace_units_conj', tr_map, tr_map]
          exact this
        unr := fun P hP hO hQP g hg => by
          rw [eq_inv_mul_push_mul f β h hg.2]; simp [LocalLiftingRing.push, hG.unr P hP hO hQP g hg]
        tw := fun i => by
          obtain ⟨e, ψ, hT⟩ := hG.tw i
          exact ⟨_, _, tw_tr f β hT (hφ i).2 h⟩ }
    refine ⟨fun i e ψ hT τ hτ => ⟨?_, fun B f β r' e' ψ' hβ h hT' => ?_⟩, hb, fun y => ?_⟩
    · obtain ⟨i0, j0, hu⟩ := tw_ne hR hQ i hG.lift hT
      have hρ1 : ρb τ = 1 := hR.unr _ (hQ.max i) (hQ.out i) (fun j => j.elim0) τ hτ
      have h2 : rr A ((r τ).val i0 j0) = (ρb τ).val i0 j0 :=
        congrArg (fun u : GL (Fin a) (kl l) => u.val i0 j0) (red_eq hG.lift hτ.2)
      rw [hT.ine τ hτ, hρ1] at h2
      have key : rr A (ψ τ - 1) * rr A (e i0 j0) = 0 := by
        have h3 : rr A ((1 - e + ψ τ • e) i0 j0) = rr A ((1 : Matrix (Fin a) (Fin a) A.R) i0 j0) := by
          rw [h2, Units.val_one]; by_cases hij : i0 = j0 <;> simp [hij, Matrix.one_apply]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_add,
          map_sub, map_mul] at h3
        rw [map_sub, map_one]; linear_combination h3
      rw [← ker_residueMap, RingHom.mem_ker]
      exact (mul_eq_zero.1 key).resolve_right (hu.map (rr A)).ne_zero
    · have hL' := (hb B f β r' hβ h).lift
      have hT2 := tw_tr f β hT (hφ i).2 h
      have he := tw_uniq hR hQ i hT2 hT'
      have := (hT2.ine τ hτ).symm.trans (hT'.ine τ hτ)
      rw [he] at this
      exact psi_eq (tw_ne hR hQ i hL' hT') this
    · obtain ⟨-, -, hpt⟩ := ptInt l E A y hR.fd
      obtain ⟨⟨σ, hσ⟩, hσL⟩ := hpt a (Gal L) ρb r hG.lift
      refine ⟨σ, hσ, ⟨hσL σ hσ, fun s hs hs' g hg => ?_, fun P hP hO hQP g hg => ?_⟩⟩
      · have := congrArg y (hG.pol s hs hs' g hg)
        rw [map_mul, map_pow, AlgHom.commutes] at this
        rw [← hσ _ (conj_mem hR.cm hs hs' hg), ← hσ _ ((Gal L).inv_mem hg)]
        exact (congrArg₂ _ rfl (tr_map _ _)).trans (this.trans (tr_map _ _).symm)
      · have : gen σ g = 1 := by rw [← hσ g hg.2]; simp [LocalLiftingRing.push, hG.unr P hP hO hQP g hg]
        exact map_inj (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective (by rw [map_one]; exact this)
  · have hU : ∀ i, ∀ g ∈ Ine (Q.P i) ⊓ Gal L, r g = 1 := fun i g hg =>
      hG.unr _ (hQ.max i) (hQ.out i) (fun j => j.elim0) g hg
    have htw : ∀ i, ∃ e, IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e 1 := fun i => by
      obtain ⟨e, he, hc, hred, hun⟩ := ex_e A (r (Q.φ i)).val (ρb (Q.φ i))
        (congrArg Units.val (red_eq hG.lift (hφ i).2)) (hQ.ss i) (Q.α i) (hQ.eig i)
      exact ⟨e, { idem := he
                  comm := fun g hg => (hc _ (comm_loc fd (hQ.max i) (hQ.frob i) hLF
                    (fun x hx => (hQ.split i hx).1) hG.lift (hU i) hg)).eq.symm
                  ine := fun g hg => by rw [hU i g hg]; simp
                  red := hred
                  unit := hun }⟩
    exact ⟨{ lift := hG.lift, pol := hG.pol,
             unr := fun P hP hO _ => hG.unr P hP hO (fun j => j.elim0),
             tw := fun i => let ⟨e, h⟩ := htw i; ⟨e, 1, h⟩ }, htw⟩

end PolarisedDeformation
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation
namespace df1
variable {a : ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ptA (fd : FiniteDimensional ℚ_[l] E) {E' : Cf l} (hE : E ≤ E')
    (fd' : FiniteDimensional ℚ_[l] E') : ∃ (A : CompleteNoetherianLocalAlgebra E) (j : Pt A), Function.Injective j ∧
      ∀ x : Ql l, x ∈ E' → ∀ o : OE E, ‖x - o‖ < 1 → ∃ b, j b = x := by
  letI : Algebra (OE E) (OE E') :=
    (Subring.inclusion (S := OE E) (T := OE E') fun o ho => ⟨hE ho.1, ho.2⟩).toAlgebra
  have := complO fd (a := l) (by simpa using l_ne) norm_natCast_coefficientRing_lt_one
  have := complO fd' (a := algebraMap (OE E) (OE E') l) (by simpa using l_ne) (by simpa using norm_l)
  obtain ⟨s, hs⟩ := net fd' (norm_pos_iff.2 (l_ne (l := l)))
  have : Module.Finite (OE E) (OE E') := fin_of (l : OE E) (Submodule.span _ s) ⟨s, rfl⟩ fun b =>
    (hs b).imp fun t h => ⟨Submodule.subset_span h.1, Ideal.mem_span_singleton.2
      (dvd_of_norm (by simpa using l_ne) (by simpa using h.2.le))⟩
  obtain ⟨m, t, ht⟩ := Module.Finite.exists_fin (R := OE E) (M := OE E')
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd'
  let a : Fin m → Ql l := fun i => ((ϖ * t i : OE E') : Ql l)
  have ha : ∀ i, ‖a i‖ < 1 := fun i => by
    simp only [a, Subring.coe_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h1 (nle (t i))
  obtain ⟨B, j, hj, -, hb⟩ := ca1.exists_injective_point_cnl fd (ι := Empty) (κ := Fin m) (fun v => v.elim)
    (fun v => v.elim) a ha
  choose b hbm hba using hb
  refine ⟨B, j, hj, fun x hx o hxo => ?_⟩
  have hx1 : ‖x - o‖ ≤ 1 := hxo.le
  let z : OE E' := ⟨x - o, mem_coefficientRing_iff.2 ⟨E'.sub_mem hx (hE o.2.1), hx1⟩⟩
  obtain ⟨w, hw⟩ := h2 z hxo
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (OE E)).1 (ht ▸ Submodule.mem_top : w ∈ _)
  refine ⟨algebraMap (OE E) B.R o + ∑ i, c i • b i, ?_⟩
  have e1 : ((ϖ * ∑ i, c i • t i : OE E') : Ql l) = ∑ i, c i • a i := by
    change (OE E').subtype (ϖ * ∑ i, c i • t i) = _
    rw [map_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    show (ϖ : Ql l) * ((c i : Ql l) * (t i : Ql l)) = (c i : Ql l) * ((ϖ : Ql l) * (t i : Ql l))
    ring
  have e2 : ∀ i, j (c i • b i) = c i • a i := fun i => by rw [map_smul, hba]
  rw [map_add, map_sum, AlgHom.commutes]
  simp only [e2]
  rw [← e1, hc, ← hw]
  show (o : Ql l) + (x - o) = x
  ring
end df1
end PolarisedDeformation
end
section

open scoped Matrix

namespace PolarisedDeformation
namespace df1
variable {a : ℕ} {K : Type} [Field K]

theorem eig_in [IsAlgClosed K] (S : Matrix (Fin a) (Fin a) K) (D : Submodule K (Fin a → K))
    (hD : D ≠ ⊥) (hinv : ∀ v ∈ D, S *ᵥ v ∈ D) : ∃ v ∈ D, v ≠ 0 ∧ ∃ β : K, S *ᵥ v = β • v := by
  have : Nontrivial D := Submodule.nontrivial_iff_ne_bot.2 hD
  let f : Module.End K D := (Matrix.toLin' S).restrict hinv
  have key : ∀ x : D, ((f x : D) : Fin a → K) = S *ᵥ x.1 := fun x => rfl
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨v, v.2, fun h => hv.2 (Subtype.ext h), c, ?_⟩
  have := congrArg Subtype.val hv.apply_eq_smul
  rw [key] at this; simpa using this

theorem surj_in (S : Matrix (Fin a) (Fin a) K) (D : Submodule K (Fin a → K))
    (hinv : ∀ v ∈ D, S *ᵥ v ∈ D) (h : ∀ v ∈ D, S *ᵥ v = 0 → v = 0) :
    ∀ u ∈ D, ∃ v ∈ D, S *ᵥ v = u := by
  let f : Module.End K D := (Matrix.toLin' S).restrict hinv
  have key : ∀ x : D, ((f x : D) : Fin a → K) = S *ᵥ x.1 := fun x => rfl
  have hi : Function.Injective f := fun x y hxy => by
    have := congrArg Subtype.val hxy
    rw [key, key] at this
    have h2 := h (x.1 - y.1) (D.sub_mem x.2 y.2) (by rw [Matrix.mulVec_sub, this, sub_self])
    exact Subtype.ext (sub_eq_zero.1 h2)
  intro u hu
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hi ⟨u, hu⟩
  exact ⟨v.1, v.2, by rw [← key, hv]⟩

theorem half [IsAlgClosed K] {S e f : Matrix (Fin a) (Fin a) K} (p : K → Prop) (he : e * e = e)
    (hf : f * f = f) (ce : Commute S e) (cf : Commute S f)
    (pe : ∀ β v, v ≠ 0 → S *ᵥ v = β • v → e *ᵥ v = v → p β)
    (pf : ∀ β v, v ≠ 0 → S *ᵥ v = β • v → f *ᵥ v = 0 → ¬ p β) : (1 - f) * e = 0 := by
  set P := 1 - f
  have cP : Commute S P := (Commute.one_right S).sub_right cf
  have hPf : f * P = 0 := by simp only [P, mul_sub, mul_one, hf, sub_self]
  let D := LinearMap.range (Matrix.toLin' (P * e))
  by_contra hne
  have hD : D ≠ ⊥ := fun h => hne (Matrix.toLin'.injective (by
    rw [map_zero]; exact LinearMap.range_eq_bot.1 h))
  have hDi : ∀ w ∈ D, S *ᵥ w ∈ D := fun w ⟨u, hu⟩ => ⟨S *ᵥ u, by
    rw [← hu]; simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← mul_assoc, cP.eq]
    rw [mul_assoc P S e, ce.eq, ← mul_assoc]⟩
  obtain ⟨w, ⟨u, hu⟩, hw0, β, hSw⟩ := eig_in S D hD hDi
  rw [Matrix.toLin'_apply] at hu
  have hfw : f *ᵥ w = 0 := by rw [← hu, Matrix.mulVec_mulVec, ← mul_assoc, hPf, zero_mul, Matrix.zero_mulVec]
  have hnp := pf β w hw0 hSw hfw
  set v := e *ᵥ u
  have hev : e *ᵥ v = v := by simp only [v, Matrix.mulVec_mulVec, he]
  have hPv : P *ᵥ v = w := by rw [← hu, Matrix.mulVec_mulVec]
  let K0 : Submodule K (Fin a → K) := LinearMap.ker (Matrix.toLin' (1 - e)) ⊓ LinearMap.ker (Matrix.toLin' P)
  have mK : ∀ k, k ∈ K0 ↔ e *ᵥ k = k ∧ P *ᵥ k = 0 := fun k => by
    simp only [K0, Submodule.mem_inf, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero, eq_comm]
  set T := S - β • 1
  have cTe : Commute T e := (ce.sub_left ((Commute.one_left e).smul_left β))
  have cTP : Commute T P := (cP.sub_left ((Commute.one_left P).smul_left β))
  have hTK : ∀ k ∈ K0, T *ᵥ k ∈ K0 := fun k hk => by
    rw [mK] at hk ⊢
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← cTe.eq, ← Matrix.mulVec_mulVec, hk.1]
    · rw [Matrix.mulVec_mulVec, ← cTP.eq, ← Matrix.mulVec_mulVec, hk.2, Matrix.mulVec_zero]
  have hT : ∀ x, T *ᵥ x = 0 → S *ᵥ x = β • x := fun x h => by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h; exact h
  have hinj : ∀ k ∈ K0, T *ᵥ k = 0 → k = 0 := fun k hk h0 => by
    by_contra hk0
    exact hnp (pe β k hk0 (hT k h0) ((mK k).1 hk).1)
  have hu0 : T *ᵥ v ∈ K0 := (mK _).2 ⟨by rw [Matrix.mulVec_mulVec, ← cTe.eq, ← Matrix.mulVec_mulVec, hev],
    by rw [Matrix.mulVec_mulVec, ← cTP.eq, ← Matrix.mulVec_mulVec, hPv, Matrix.sub_mulVec, hSw,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]⟩
  obtain ⟨k, hk, hTk⟩ := surj_in T K0 hTK hinj _ hu0
  have hk' := (mK k).1 hk
  have h1 : T *ᵥ (v - k) = 0 := by rw [Matrix.mulVec_sub, hTk, sub_self]
  have h2 : P *ᵥ (v - k) = w := by rw [Matrix.mulVec_sub, hPv, hk'.2, sub_zero]
  have h3 : v - k ≠ 0 := fun h => hw0 (by rw [← h2, h, Matrix.mulVec_zero])
  exact hnp (pe β (v - k) h3 (hT _ h1) (by rw [Matrix.mulVec_sub, hev, hk'.1]))

theorem idem_eq [IsAlgClosed K] {S e f : Matrix (Fin a) (Fin a) K} (p : K → Prop) (he : e * e = e)
    (hf : f * f = f) (ce : Commute S e) (cf : Commute S f)
    (pe : ∀ β v, v ≠ 0 → S *ᵥ v = β • v → (e *ᵥ v = v → p β) ∧ (e *ᵥ v = 0 → ¬ p β))
    (pf : ∀ β v, v ≠ 0 → S *ᵥ v = β • v → (f *ᵥ v = v → p β) ∧ (f *ᵥ v = 0 → ¬ p β)) : e = f := by
  have c1 : ∀ {x : Matrix (Fin a) (Fin a) K} (v : Fin a → K), (1 - x) *ᵥ v = v ↔ x *ᵥ v = 0 := fun v => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self]
  have c2 : ∀ {x : Matrix (Fin a) (Fin a) K} (v : Fin a → K), (1 - x) *ᵥ v = 0 ↔ x *ᵥ v = v := fun v => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  have i1 : ∀ {x : Matrix (Fin a) (Fin a) K}, x * x = x → (1 - x) * (1 - x) = 1 - x := fun h => by
    simp only [mul_sub, sub_mul, mul_one, one_mul, h]; abel
  have h1 := half p he hf ce cf (fun β v h0 h1 h2 => (pe β v h0 h1).1 h2)
    (fun β v h0 h1 h2 => (pf β v h0 h1).2 h2)
  have h2 := half p hf he cf ce (fun β v h0 h1 h2 => (pf β v h0 h1).1 h2)
    (fun β v h0 h1 h2 => (pe β v h0 h1).2 h2)
  have h3 := half (fun β => ¬ p β) (i1 he) (i1 hf) ((Commute.one_right S).sub_right ce)
    ((Commute.one_right S).sub_right cf) (fun β v h0 h1 h2 => (pe β v h0 h1).2 ((c1 v).1 h2))
    (fun β v h0 h1 h2 => not_not.2 ((pf β v h0 h1).1 ((c2 v).1 h2)))
  rw [sub_sub_cancel] at h3
  have e1 : e = f * e := by rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1
  have e3 : f = f * e := by rw [mul_sub, mul_one, sub_eq_zero] at h3; exact h3
  rw [e1, ← e3]
end df1
end PolarisedDeformation
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation
namespace df1
variable {a : ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem sum_lt {ι : Type} (s : Finset ι) (f : ι → Ql l) {C : ℝ} (hC : 0 < C)
    (h : ∀ i ∈ s, ‖f i‖ < C) : ‖∑ i ∈ s, f i‖ < C :=
  Finset.sum_induction _ (fun x => ‖x‖ < C) (fun _ _ => norm_add_lt_of_lt_of_lt₂) (by simpa using hC) h

theorem sum_le {ι : Type} (s : Finset ι) (f : ι → Ql l) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  Finset.sum_induction _ (fun x => ‖x‖ ≤ C)
    (fun x y hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)) (by simpa using hC) h

theorem exists_norm_apply_max {v : Fin a → Ql l} (hv : v ≠ 0) : ∃ k, 0 < ‖v k‖ ∧ ∀ m, ‖v m‖ ≤ ‖v k‖ := by
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hv
  have : Nonempty (Fin a) := ⟨m⟩
  obtain ⟨k, hk⟩ := Finite.exists_max (fun m => ‖v m‖)
  exact ⟨k, (norm_pos_iff.2 hm).trans_le (hk m), hk⟩

theorem small {N : Matrix (Fin a) (Fin a) (Ql l)} (hN : ∀ i j, ‖N i j‖ < 1) {v : Fin a → Ql l}
    (hv : v ≠ 0) {γ : Ql l} (h : N *ᵥ v = γ • v) : ‖γ‖ < 1 := by
  obtain ⟨k, hk0, hk⟩ := exists_norm_apply_max hv
  have h1 := congrFun h k
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : ‖γ * v k‖ < ‖v k‖ := h1 ▸ sum_lt _ _ hk0 fun m _ => by
    rw [norm_mul]
    calc ‖N k m‖ * ‖v m‖ ≤ ‖N k m‖ * ‖v k‖ := mul_le_mul_of_nonneg_left (hk m) (norm_nonneg _)
      _ < ‖v k‖ := mul_lt_of_lt_one_left hk0 (hN k m)
  rw [norm_mul] at h2
  exact (mul_lt_iff_lt_one_left hk0).1 h2

theorem big {W : Matrix (Fin a) (Fin a) (Ql l)} (hW : ∀ i j, ‖W i j‖ ≤ 1) {v : Fin a → Ql l}
    (hv : v ≠ 0) {γ : Ql l} (h : v = γ • (W *ᵥ v)) : ¬ ‖γ‖ < 1 := by
  obtain ⟨k, hk0, hk⟩ := exists_norm_apply_max hv
  have h1 := congrFun h k
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : ‖∑ m, W k m * v m‖ ≤ ‖v k‖ := sum_le _ _ (norm_nonneg _) fun m _ => by
    rw [norm_mul]
    calc ‖W k m‖ * ‖v m‖ ≤ 1 * ‖v k‖ := mul_le_mul (hW k m) (hk m) (norm_nonneg _) zero_le_one
      _ = ‖v k‖ := one_mul _
  intro hγ
  have : ‖v k‖ < ‖v k‖ := by
    calc ‖v k‖ = ‖γ‖ * ‖∑ m, W k m * v m‖ := by rw [← norm_mul, ← h1]
      _ ≤ ‖γ‖ * ‖v k‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ < ‖v k‖ := mul_lt_of_lt_one_left hk0 hγ
  exact lt_irrefl _ this

theorem J_alg (A : CompleteNoetherianLocalAlgebra E) (j : Pt A) (α : OE E) :
    (j : A.R →+* Ql l).mapMatrix (algebraMap (OE E) (Matrix (Fin a) (Fin a) A.R) α) =
      (α : Ql l) • (1 : Matrix (Fin a) (Fin a) (Ql l)) := by
  ext i k; by_cases h : i = k <;> simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply, h] <;> rfl

theorem f_eq (A : CompleteNoetherianLocalAlgebra E) (j : Pt A) (M eA : Matrix (Fin a) (Fin a) A.R) (α : OE E)
    (he : eA * eA = eA) (hc : Commute M eA)
    (hred : EntriesMemIdeal₂ (maximalIdeal A.R) ((M - algebraMap (OE E) _ α) * eA))
    (hun : IsUnit ((M - algebraMap (OE E) _ α) * (1 - eA) + eA)) (eQ : Matrix (Fin a) (Fin a) (Ql l))
    (hQ1 : eQ * eQ = eQ) (hQ2 : Commute ((j : A.R →+* Ql l).mapMatrix M) eQ)
    (hQ3 : ∀ (β : Ql l) v, v ≠ 0 → (j : A.R →+* Ql l).mapMatrix M *ᵥ v = β • v →
      (eQ *ᵥ v = v → ‖β - α‖ < 1) ∧ (eQ *ᵥ v = 0 → ¬ ‖β - α‖ < 1)) :
    (j : A.R →+* Ql l).mapMatrix eA = eQ := by
  set J : Matrix (Fin a) (Fin a) A.R →+* Matrix (Fin a) (Fin a) (Ql l) := (j : A.R →+* Ql l).mapMatrix
  have hal := J_alg (a := a) A j α
  refine idem_eq (fun β => ‖β - α‖ < 1) (by rw [← map_mul, he]) hQ1 (hc.map J) hQ2
    (fun β v hv hSv => ⟨fun h1 => ?_, fun h1 => ?_⟩) hQ3
  · refine small (N := J ((M - algebraMap (OE E) _ α) * eA)) (fun i k => pt_lt j (hred i k)) hv ?_
    rw [map_mul, map_sub, hal, ← Matrix.mulVec_mulVec, h1, Matrix.sub_mulVec, hSv, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_smul]
  · obtain ⟨W, hW⟩ := hun.exists_left_inv
    refine big (W := J W) (fun i k => pt_le A j _) hv ?_
    have hU : J ((M - algebraMap (OE E) _ α) * (1 - eA) + eA) *ᵥ v = (β - α) • v := by
      have h2 : (1 - J eA) *ᵥ v = v := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, h1, sub_zero]
      rw [map_add, map_mul, map_sub, map_sub, map_one, hal, Matrix.add_mulVec, h1, add_zero,
        ← Matrix.mulVec_mulVec, h2, Matrix.sub_mulVec, hSv, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_smul]
    rw [← Matrix.mulVec_smul, ← hU, Matrix.mulVec_mulVec, ← map_mul, hW, map_one, Matrix.one_mulVec]
end df1
end PolarisedDeformation
end
