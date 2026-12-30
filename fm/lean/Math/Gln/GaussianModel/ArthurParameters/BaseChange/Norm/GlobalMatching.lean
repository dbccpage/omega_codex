import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.DoubleCosets
import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.CosetLift
import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.TorusCohomology

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Norms
open NumberField Chevalley Module
open GaussianFoundations.Ideles (Place)
open DoubleCoset (doubleCoset)
open scoped AdeleRing Pointwise
variable {ι n E F : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] {v : Place E} {w : Place F} (c : Convenient v w) {θ : Gal(F/E)} {M m : ℕ} {μ : ι → ℤ} {z : ι → (w.adicCompletion F)ˣ}

section
variable {A : Type} [Group A]

theorem twistedNorm_last (h : A) : twistedNorm (fun x k => x (k + 1)) (Pi.mulSingle (Fin.last m) h : _ → A) (m + 1) = fun _ => h := by
  have (k : ℕ) (le : k ≤ m + 1) (j) : twistedNorm (fun x k => x (k + 1)) (Pi.mulSingle (Fin.last m) h : _ → A) k j = if m < j + k then h else 1 := by
    induction k generalizing j with
    | zero => simp [twistedNorm, j.is_le.not_gt]
    | succ k ih => rw [twistedNorm, Pi.mul_apply, ih (by omega), Fin.val_add_one, Pi.mulSingle_apply]; split_ifs <;> first | (simp; done) | grind
  exact funext fun j => (this _ le_rfl j).trans (ite_eq_left (by omega))

theorem exists_const {x y : Fin (m + 1) → A} (h : ∀ k, x k * y (k + 1) = y k * x k) : ∃ r, r * y * r⁻¹ = fun _ => y 0 := by
  choose r e using fun k => isConj_iff.1 (Fin.induction (motive := fun k => IsConj (y k) (y 0)) (.refl _)
    (fun k => (isConj_iff.2 ⟨_, mul_inv_eq_of_eq_mul (Fin.coeSucc_eq_succ ▸ h k.castSucc)⟩).trans) k)
  exact ⟨r, funext e⟩

end

theorem below_aut_iff {u u' : Place F} : below (θ : F →+* F) u = u' ↔ θ • u'.asIdeal = u.asIdeal := by
  rw [IsDedekindDomain.HeightOneSpectrum.ext_iff, show (below (θ : F →+* F) u).asIdeal = θ⁻¹ • u.asIdeal from
    Ideal.ext fun _ => (Ideal.mem_inv_pointwise_smul_iff (a := θ)).symm, inv_smul_eq_iff, eq_comm]

include c

theorem away_twist (g) : away G w (twist G θ g) = twist G θ (away G w g) :=
  away_map (fun u => by rw [below_aut_iff, c.fixed, eq_comm, IsDedekindDomain.HeightOneSpectrum.ext_iff]) g

theorem away_extend (g) : away G w (extend G E F g) = extend G E F (away G v g) := by
  refine away_map (fun u => ⟨fun e => ?_, (· ▸ c.below_eq)⟩) g
  have := c.galois
  have := c.liesOver
  have : u.asIdeal.LiesOver v.asIdeal := ⟨congr($(e).asIdeal).symm⟩
  obtain ⟨σ, e⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal u.asIdeal Gal(F/E)
  exact IsDedekindDomain.HeightOneSpectrum.ext (e.symm.trans (c.fixed σ))

theorem component_twist (g) : G.component w (twist G θ g) = G.mapPoints (localMap _ (c.below_aut θ)) (G.component w g) := component_map G _ g
theorem component_extend (g) : G.component w (extend G E F g) = G.mapPoints (localMap _ c.below_eq) (G.component v g) := component_map G _ g

theorem extend_mem_level (g) : extend G E F g ∈ level G w M ↔ g ∈ level G v M := by
  rw [mem_level, mem_level, away_extend c, component_extend c, map_mem_radical, extend, map_mem_principal]

theorem exists_good (ne : θ ≠ 1) : ∃ N ≠ 0, ∀ M, N ∣ M → Good (θ : F →+* F) (finrank E F) M := by
  have := c.galois
  obtain ⟨a, moves⟩ : ∃ a : 𝓞 F, θ • a ≠ a := not_forall.1 fun h => ne ((IsGaloisGroup.faithful (𝓞 E) (B := 𝓞 F)).eq_of_smul_eq_smul (by simpa using h))
  refine ⟨(Ideal.span {θ • a - a}).absNorm, Ideal.absNorm_eq_zero_iff.not.2 (by simpa [sub_eq_zero]), fun M dvd => ⟨c.prime, c.odd,
    (orderOf_coe θ).trans (generates c.prime ne).1, fun u e => (GaussianFoundations.Ideles.norm_nat_le u _).eq_of_not_lt fun lt => ?_, a, fun u => ⟨GaussianFoundations.Ideles.norm_int_le u a, ?_⟩⟩⟩
  · exact ne (c.split u θ ((GaussianFoundations.Ideles.norm_int_lt_iff u _).1 (by simpa using lt)) (below_aut_iff.1 e))
  obtain ⟨b, e⟩ := (Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (.span {θ • a - a}))).trans (Nat.cast_dvd_cast dvd)
  rw [← map_natCast (algebraMap F _), ← map_natCast (algebraMap (𝓞 F) F), e, map_mul, map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (GaussianFoundations.Ideles.norm_int_le u b)

local notation "J" => extend G E F
local notation "Θ" => twist G θ
local notation "D" => doubleCoset (Chevalley.place v G (toral G (Convenient.norm c ∘ z))) (level G v M) (level G v M)
local notation "D'" => doubleCoset (Chevalley.place w G (toral G z)) (level G w M) (level G w M)

namespace Data
variable (h : Data G θ M μ z) (big : Large G (finrank E F)) (S : Splitting G θ m) {y : G.Space F}
include h big

theorem exists_root {x} (mem : x ∈ D) (loop : J x • y = y) : ∃ δ, twistedNorm Θ δ (finrank E F) = J x ∧
    S.toMulEquiv (toReal G F δ) = Pi.mulSingle (Fin.last m) (toReal G E x) ∧ ∀ g', g' * δ * (Θ g')⁻¹ ∈ D' ↔ ∃ g, g' * (J g)⁻¹ ∈ level G w M ∧ g * x * g⁻¹ ∈ D := by
  have up {g} : away G w (J g) ∈ principal G F M ↔ away G v g ∈ principal G E M := by rw [away_extend c, extend, map_mem_principal]
  have conj (g x) : twistedNorm Θ (g * x * (Θ g)⁻¹) (finrank E F) = g * twistedNorm Θ x (finrank E F) * g⁻¹ := by
    rw [Change.twistedNorm_conj, twist, iterate_mapPoints_eq G h.good.iterate]
  have an := map_twistedNorm (away G w) (away_twist c (θ := θ))
  rw [mem_double] at mem
  obtain ⟨Ω, _, _, _, ⟨f⟩⟩ := exists_frame h.good big loop _ (h.isSplit c mem.2 (g := 1) (by rw [component_extend c]; exact .one_left _))
  obtain ⟨s, -, ns, sub⟩ := f.exists_root big (x := 1) (t := away G w (J x)) (by simp [← twist.eq_def]) (ext_away w (by simp) (by simp) (by simp))
    (by simp [← twist.eq_def, away_extend c]) (up.2 mem.1)
  simp only [one_mul, inv_one, mul_one] at ns
  obtain ⟨d, nd, support⟩ := h.exists_lift c mem.2
  obtain ⟨δ, real, rfl, rest⟩ := exists_mix G w s (S.toMulEquiv.symm (Pi.mulSingle (Fin.last m) (toReal G E x))) d
  rw [S.toMulEquiv.eq_symm_apply] at real
  have norm : twistedNorm Θ δ (finrank E F) = J x := by
    refine ext_away w (S.toMulEquiv.injective ?_) (by rw [map_twistedNorm (G.component w) (component_twist c (θ := θ)), nd, component_extend c]) ?_
    · refine (map_twistedNorm (S.toMulEquiv.toMonoidHom.comp (toReal G F)) (θ' := fun x k => x (k + 1)) (fun g => funext (S.twist g)) ..).trans ?_
      rw [S.degree, funext (S.extend x), ← twistedNorm_last (toReal G E x), ← real]; rfl
    · rw [an, rest, ← an]; exact (congrArg _ ns).trans (away_away ..)
  replace sub (g) (m : away G w (g * J x * g⁻¹) ∈ principal G F M) : away G w (g * δ * g⁻¹) ∈ principal G F M := by
    simp only [map_mul, map_inv, rest] at m ⊢
    simpa using away_mem w (sub _ m)
  refine ⟨δ, norm, real, fun g' => ?_⟩
  simp only [mem_double, mem_level, ← up, map_mul (G.component _), map_inv (G.component _), map_mul J, map_inv J, component_twist c, component_extend c, support]
  refine ⟨fun ⟨m, a, ma, mD⟩ => ?_, fun ⟨g, ⟨p, q⟩, r, s⟩ => ⟨?_, _, q, s⟩⟩
  · have mx := twistedNorm_mem (θ := Θ) (fun _ => (map_mem_principal _).2) m (finrank E F)
    rw [← an, conj, norm] at mx
    obtain ⟨k, mk, fix : _ * Θ k = k⟩ := h.good.exists_fixed (G := G) (c := away G w (g' * 1 * (Θ g')⁻¹))
      (by simpa [mul_assoc] using mul_mem (inv_mem (sub _ mx)) m) ((an ..).symm.trans (by rw [conj]; simp))
    obtain ⟨b, p, q, r⟩ := exists_mix G w (k⁻¹ * g') 1 (G.mapPoints (localMap _ c.below_eq) a)
    obtain ⟨g, rfl⟩ := exists_extend G θ c.prime h.ne (g := b) <| ext_away w (by simp [twist, toReal_map, p]) (by rw [component_twist c, q, aut_up G c]) <| by
      rw [away_twist c, r, ← away_twist c]
      simpa [mul_assoc] using congr(away G w (g'⁻¹ * $fix)⁻¹)
    rw [component_extend c, (mapPoints_injective (localMap _ c.below_eq).injective).eq_iff] at q
    replace mk := away_mem w mk
    exact ⟨g, ⟨by simpa [r] using mk, q ▸ ma⟩, by simpa [r, mul_assoc] using mul_mem (mul_mem (inv_mem mk) mx) mk, q ▸ mD⟩
  · have : Θ _ ∈ _ := (map_mem_principal _).2 p
    rw [← away_twist c] at this
    simpa [mul_assoc] using mul_mem (mul_mem p (sub _ r)) (inv_mem this)

include S

theorem exists_loop {x} (mem : x ∈ D') (loop : twistedNorm Θ x (finrank E F) • y = y) : ∃ g, ∃ a ∈ D, g * twistedNorm Θ x (finrank E F) * g⁻¹ = J a := by
  have an := map_twistedNorm (away G w) (away_twist c (θ := θ))
  rw [mem_double] at mem
  obtain ⟨a, b, mb, e⟩ := h.exists_norm c mem.2
  have mγ := twistedNorm_mem (θ := Θ) (fun _ => (map_mem_principal _).2) mem.1 (finrank E F)
  have semi := twistedNorm_semiconj Θ (iterate_mapPoints_eq G h.good.iterate x)
  rw [← an] at mγ
  rw [← map_twistedNorm (G.component w) (component_twist c (θ := θ))] at e
  generalize norm : twistedNorm Θ x (finrank E F) = γ at *
  obtain ⟨Ω, _, _, _, ⟨f⟩⟩ := exists_frame h.good big loop _ (h.isSplit c mb (e ▸ SemiconjBy.conj_mk a _).inv_symm_left)
  obtain ⟨s, comm, ns, sub⟩ := f.exists_root big (t := (away G w γ)⁻¹) (mul_inv_eq_of_eq_mul semi) (ext_away w (by simp) (by simp) (by simp))
    (by rw [← twist, map_inv, ← away_twist c]
        exact ext_away w (by simp) (by simp) (by simpa [mul_assoc] using congr(away G w ($semi * x⁻¹)⁻¹))) (inv_mem mγ)
  obtain ⟨k, mk, fix : _ * Θ k = k⟩ := h.good.exists_fixed (G := G) (c := away G w (s * x))
    (by simpa using mul_mem (away_mem w (sub 1 (by simpa))) mem.1) ((an ..).symm.trans (by rw [twistedNorm_mul, norm, twist, ns]; simp))
  obtain ⟨r, const⟩ := exists_const (x := S.toMulEquiv (toReal G F x)) (y := S.toMulEquiv (toReal G F γ)) fun k => by
    simpa [S.twist] using congr(S.toMulEquiv (toReal G F $semi) k)
  obtain ⟨g, p, rfl, q⟩ := exists_mix G w k⁻¹ (S.toMulEquiv.symm r) a
  rw [← map_inv, ← map_mul, ← map_mul] at e
  replace const : S.toMulEquiv (toReal G F (g * γ * g⁻¹)) = _ := .trans (by simp [p]) const
  obtain ⟨a, ea⟩ := exists_extend G θ c.prime h.ne (g := g * γ * g⁻¹) <| ext_away w (S.toMulEquiv.injective (funext fun k => by rw [S.twist, const]))
    (by rw [component_twist c, e, aut_up G c]) <| by
      have p : away G w (Θ g) = away G w (g * s * x) := by rw [away_twist c, q, ← away_twist c, map_inv, eq_inv_mul_of_mul_eq fix]; simp [q, mul_assoc]
      simpa [p, eq_inv_mul_of_mul_eq semi, mul_assoc] using congr(away G w (g * $(comm.mul_inv_cancel) * g⁻¹))
  refine ⟨g, a, mem_double.2 ⟨(map_mem_principal (algebraMap E F)).1 ?_, ?_⟩, ea.symm⟩
  · rw [← extend, ← away_extend c, ea]
    simpa [q] using away_mem w (mul_mem (mul_mem (inv_mem mk) mγ) mk)
  · rw [← ea, component_extend c] at e
    rwa [mapPoints_injective (localMap _ c.below_eq).injective e]

theorem exists_matching : ∃ X : Matching J Θ (spin G θ) (level G w M) D D', ∀ k,
    S.toMulEquiv (toReal G F (X.δ k)) = Pi.mulSingle (Fin.last m) (toReal G E (X.h k)) ∧ SameFlat G (J (X.h k)) (X.ω k) (X.ω' k) := by
  have order : ∀ g, (Θ)^[finrank E F] g = g := iterate_mapPoints_eq G h.good.iterate
  refine (Norms.exists_matching (isClosedEmbedding_extend G).injective (fun g => ⟨exists_extend G θ c.prime h.ne, fun ⟨_, e⟩ => e ▸ twist_extend ..⟩) order
    (QuotientGroup.forall_mk.2 fun g => ?_) (spin_smul G θ) (fun γ y t => t.1.1 ∈ Algebra.adjoin 𝔸[F] {γ.1.1} ∧ ∃ Z, IsCompact Z ∧ ∀ k : ℤ, t ^ k • y ∈ Z)
    (fun x δ => S.toMulEquiv (toReal G F δ) = Pi.mulSingle (Fin.last m) (toReal G E x)) (fun x m y loop => ?_) (fun _ m _ => h.exists_root c big S m)
    fun _ m _ => h.exists_loop c big S m).imp fun X p k => ⟨(p k).1, X.loop k, (p k).2⟩
  · exact (Function.Semiconj.iterate_right (f := QuotientGroup.mk) (ga := Θ) (gb := spin G θ) (fun _ => rfl) _ g).symm.trans (congrArg _ (order g))
  obtain ⟨Ω, _, _, _, ⟨f⟩⟩ := exists_frame h.good big loop _ (h.isSplit c (mem_double.1 m).2 (g := 1) (by rw [component_extend c]; exact .one_left _))
  exact f.toral (twist_extend G θ x)

end Data
end ArthurParameters.Change.Norms
