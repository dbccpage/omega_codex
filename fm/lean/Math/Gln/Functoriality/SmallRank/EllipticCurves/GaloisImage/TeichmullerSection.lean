import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.TeichmullerQuadraticTwisting
variable {l : ℕ} [Fact l.Prime]

theorem zmod_uniq (f : ℤ_[l] →+* ZMod l) (x : ℤ_[l]) : f x = PadicInt.toZMod x := by
  have h := PadicInt.toZMod_spec x
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨y, hy⟩ := h
  have e : x = ((PadicInt.toZMod x).val : ℤ_[l]) + l * y := by
    rw [← hy, ZMod.natCast_val]; ring
  have := congrArg f e
  rw [map_add, map_mul, map_natCast, map_natCast, ZMod.natCast_val, ZMod.cast_id', id, CharP.cast_eq_zero, zero_mul, add_zero] at this
  exact this

theorem ex_T : ∃ T : (ZMod l)ˣ →* ℤ_[l]ˣ, ∀ a, um l (T a) = a := by
  let T0 : ZMod l →* ℤ_[l] := ((WittVector.equiv l).toRingHom.toMonoidHom).comp (WittVector.teichmuller l)
  refine ⟨Units.map T0, fun a => Units.ext ?_⟩
  show PadicInt.toZMod (T0 a) = a
  rw [← zmod_uniq ((WittVector.constantCoeff).comp (WittVector.equiv l).symm.toRingHom)]
  simp [T0]

theorem conj_fin (N : Fld) (fd : FiniteDimensional ℚ N) : ∃ N' : Fld, FiniteDimensional ℚ N' ∧
    ∀ (s g : G), g ∈ Gal N' → s * g * s⁻¹ ∈ Gal N := by
  refine ⟨IntermediateField.normalClosure ℚ N Qb, inferInstance, fun s g hg => mem_Gal.2 fun x hx => ?_⟩
  have : s⁻¹ x ∈ IntermediateField.normalClosure ℚ N Qb :=
    AlgHom.fieldRange_le_normalClosure (((s⁻¹ : G) : Qb →ₐ[ℚ] Qb).comp N.val) ⟨⟨x, hx⟩, rfl⟩
  have e := mem_Gal.1 hg _ this
  show s (g (s⁻¹ x)) = x
  rw [e]; exact s.apply_symm_apply x

theorem gal_anti {a b : Fld} (h : a ≤ b) : Gal b ≤ Gal a := fun _ hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)

theorem hom_conj {A : Type} [CommGroup A] {H : Subgroup G} {χ : G → A} (h : IsHom H χ) {a g : G} (ha : a ∈ H)
    (hg : g ∈ H) : χ (a * g * a⁻¹) = χ g := by
  have m : a * g * a⁻¹ ∈ H := H.mul_mem (H.mul_mem ha hg) (H.inv_mem ha)
  have := h _ m a ha
  rw [inv_mul_cancel_right, h a ha g hg, mul_comm] at this
  exact (mul_right_cancel this).symm

theorem conj_mem_inertia_smul_of_mem {P : Ideal Zb} {g : G} (s : G) (h : g ∈ Ine P) : s * g * s⁻¹ ∈ Ine (s • P) := by
  have h' : ∀ x : Zb, g • x - x ∈ P := h
  show ∀ x : Zb, (s * g * s⁻¹) • x - x ∈ s • P
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul, mul_smul, inv_smul_smul]
  exact h' _

theorem nat_smul_mem {P : Ideal Zb} (s : G) (n : ℕ) : (n : Zb) ∈ s • P ↔ (n : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, show s⁻¹ • (n : Zb) = n from map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) n]

theorem off_smul {P : Ideal Zb} {B : Finset ℕ} (s : G) : Off B (s • P) ↔ Off B P := by
  simp only [Off, nat_smul_mem]

theorem under_smul {F : Fld} {P : Ideal Zb} {s : G} (hs : s ∈ Gal F) : (s • P).under (𝓞 F) = P.under (𝓞 F) := by
  ext x
  simp only [Ideal.under_def, Ideal.mem_comap]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : s⁻¹ • (algebraMap (𝓞 F) Zb x) = algebraMap (𝓞 F) Zb x := by
    apply Subtype.ext
    exact mem_Gal.1 ((Gal F).inv_mem hs) _ (x : F).2
  rw [this]

theorem qe {k k' : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] {P : Ideal Zb} [P.IsMaximal] (h : k ≤ k')
    (hl : loc k P ≤ Gal k') : normOfPlaceUnder k' P = normOfPlaceUnder k P := by
  obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ h P
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob k P
  have : f = 1 := by_contra fun c => one_ne_zero
    (WeilDeligneTheory.small_deg (r := 1) hf (by omega) (by simpa using WeilDeligneTheory.frob_iff.1 hφ) (hl (WeilDeligneTheory.frob_loc hφ)))
  rw [this, pow_one] at hf; exact hf

theorem frob_up {k k' : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] {P : Ideal Zb} [P.IsMaximal] {φ : G}
    (h : k ≤ k') (hl : loc k P ≤ Gal k') (hφ : IsFrob k P φ) : IsFrob k' P φ :=
  ⟨hl (WeilDeligneTheory.frob_loc hφ), fun x => by
    have := hφ.2 x
    rw [show Nat.card (𝓞 k' ⧸ P.under (𝓞 k')) = Nat.card (𝓞 k ⧸ P.under (𝓞 k)) from qe h hl]; exact this⟩

theorem frob_conj {F : Fld} {P : Ideal Zb} {φ s : G} (hs : s ∈ Gal F) (hφ : IsFrob F P φ) :
    IsFrob F (s • P) (s * φ * s⁻¹) := by
  refine ⟨(Gal F).mul_mem ((Gal F).mul_mem hs hφ.1) ((Gal F).inv_mem hs), fun x => ?_⟩
  rw [under_smul hs, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul, mul_smul, inv_smul_smul, smul_pow']
  exact hφ.2 _

section Qd
variable {F M : Fld} {s s' g : G}
theorem q_conj (hQ : IsQuadraticExtensionFld F M) (hs : s ∈ Gal F) (hn : s ∉ Gal M) (hg : g ∈ Gal M) : s * g * s⁻¹ ∈ Gal M := by
  have hf := gal_anti hQ.le hg
  exact hQ.two _ ((Gal F).mul_mem hs hf) _ ((Gal F).inv_mem hs)
    (fun c => hn (by simpa using (Gal M).mul_mem c ((Gal M).inv_mem hg))) (fun c => hn (by simpa using (Gal M).inv_mem c))

def tw {A : Type} [CommGroup A] (s : G) (χ : G → A) (g : G) : A := χ g / χ (s * g * s⁻¹)

variable {A : Type} [CommGroup A] {χ : G → A}
theorem tw_hom (hQ : IsQuadraticExtensionFld F M) (hs : s ∈ Gal F) (hn : s ∉ Gal M) (hχ : IsHom (Gal M) χ) : IsHom (Gal M) (tw s χ) := by
  intro a ha b hb
  simp only [tw]
  rw [show s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) by group, hχ a ha b hb,
    hχ _ (q_conj hQ hs hn ha) _ (q_conj hQ hs hn hb)]
  exact mul_div_mul_comm ..

theorem tw_nrm (hQ : IsQuadraticExtensionFld F M) (hs : s ∈ Gal F) (hn : s ∉ Gal M) (hχ : IsHom (Gal M) χ) (hs' : s' ∈ Gal F)
    (hn' : s' ∉ Gal M) (hg : g ∈ Gal M) : tw s χ g * tw s χ (s' * g * s'⁻¹) = 1 := by
  have a : s' * s⁻¹ ∈ Gal M := hQ.two _ hs' _ ((Gal F).inv_mem hs) hn' (fun c => hn (by simpa using (Gal M).inv_mem c))
  have b : s * s' ∈ Gal M := hQ.two _ hs _ hs' hn hn'
  have e1 : χ (s' * g * s'⁻¹) = χ (s * g * s⁻¹) := by
    rw [show s' * g * s'⁻¹ = (s' * s⁻¹) * (s * g * s⁻¹) * (s' * s⁻¹)⁻¹ by group]
    exact hom_conj hχ a (q_conj hQ hs hn hg)
  have e2 : χ (s * (s' * g * s'⁻¹) * s⁻¹) = χ g := by
    rw [show s * (s' * g * s'⁻¹) * s⁻¹ = (s * s') * g * (s * s')⁻¹ by group]
    exact hom_conj hχ b hg
  simp only [tw, e1, e2]
  rw [div_mul_div_comm, mul_comm, div_self']

theorem tw_unr {B : Finset ℕ} (hQ : IsQuadraticExtensionFld F M) (hs : s ∈ Gal F) (hn : s ∉ Gal M)
    (hu : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → ∀ g ∈ Ine P ⊓ Gal M, χ g = 1) {P : Ideal Zb}
    (hP : P.IsMaximal) (ho : ¬ Off B P) (hg : g ∈ Ine P ⊓ Gal M) : tw s χ g = 1 := by
  rw [tw, hu P hP ho g hg, hu (s • P) (WeilDeligneTheory.smul_max hP s) (by rwa [off_smul]) _ ⟨conj_mem_inertia_smul_of_mem s hg.1, q_conj hQ hs hn hg.2⟩,
    div_one]

variable {l : ℕ} [Fact l.Prime]
theorem cm_tw {ψ : G → ℤ_[l]ˣ} {χ : G → (ZMod l)ˣ} (T : (ZMod l)ˣ →* ℤ_[l]ˣ) {B : Finset ℕ} (hQ : IsQuadraticExtensionFld F M)
    (hs : s ∈ Gal F) (hn : s ∉ Gal M) (hl : SplC l M) (hB : l ∈ B) (hψ : IsCMTypeCharacter F M ψ) (hχ : IsOpenKernelHom (Gal M) χ)
    (hu : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → ∀ g ∈ Ine P ⊓ Gal M, χ g = 1) :
    IsCMTypeCharacter F M (fun g => ψ g * T (tw s χ g)) := by
  have hh := tw_hom hQ hs hn hχ.1
  obtain ⟨N1, f1, h1⟩ := hχ.2
  obtain ⟨N2, f2, h2⟩ := conj_fin N1 f1
  have tn : ∀ g ∈ Gal M, g ∈ Gal N2 → tw s χ g = 1 := fun g a b => by
    have b' : g ∈ Gal N1 := by simpa using h2 1 g b
    rw [tw, h1 g ⟨a, b'⟩, h1 _ ⟨q_conj hQ hs hn a, h2 s g b⟩, div_one]
  refine ⟨⟨fun a ha b hb => ?_, fun n => ?_⟩, fun s' hs' hn' g hg => ?_, fun P hP hl' => ?_, ?_⟩
  · beta_reduce
    rw [hψ.cz.1 a ha b hb, hh a ha b hb, map_mul]
    exact mul_mul_mul_comm ..
  · obtain ⟨N, fN, hN⟩ := hψ.cz.2 n
    refine ⟨N ⊔ N2, inferInstance, fun g hg => ?_⟩
    beta_reduce
    rw [tn g hg.1 (gal_anti le_sup_right hg.2), map_one, mul_one]
    exact hN g ⟨hg.1, gal_anti le_sup_left hg.2⟩
  · beta_reduce
    rw [mul_mul_mul_comm, ← map_mul, tw_nrm hQ hs hn hχ.1 hs' hn' hg, map_one, mul_one]
    exact hψ.nrm s' hs' hn' g hg
  · have ho : ¬ Off B P := fun c => c l hB Fact.out hl'
    have t1 : ∀ g ∈ Ine P, T (tw s χ g) = 1 := fun g hg => by
      rw [tw_unr hQ hs hn hu hP ho ⟨hg, hl P hP hl' (Ine_le_Dec P hg)⟩, map_one]
    rcases hψ.ell P hP hl' with h | h
    · exact Or.inl fun g hg => by beta_reduce; rw [t1 g hg, mul_one, h g hg]
    · exact Or.inr fun g hg => by beta_reduce; rw [t1 g hg, mul_one, h g hg]
  · obtain ⟨B₁, hB₁⟩ := hψ.fin
    obtain ⟨B₂, hB₂⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal f2
    refine ⟨B₁ ∪ B₂, fun P hP ho g hg => ?_⟩
    beta_reduce
    rw [tn g hg.2 (hB₂ P hP (fun p hp => ho p (Finset.mem_union_right _ hp)) hg.1), map_one, mul_one]
    exact hB₁ P hP (fun p hp => ho p (Finset.mem_union_left _ hp)) g hg

def dg {A : Type} [CommRing A] (a b : Aˣ) : GL (Fin 2) A :=
  ⟨!![(a : A), 0; 0, b], !![((a⁻¹ : Aˣ) : A), 0; 0, ((b⁻¹ : Aˣ) : A)], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩
def ad {A : Type} [CommRing A] (a b : Aˣ) : GL (Fin 2) A :=
  ⟨!![0, (a : A); b, 0], !![0, ((b⁻¹ : Aˣ) : A); ((a⁻¹ : Aˣ) : A), 0], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩
section
variable {R : Type} [CommRing R] (a b c d : Rˣ)
theorem diag_mul_diag : dg a b * dg c d = dg (a * c) (b * d) := Units.ext (by simp [dg])
theorem dg_mul_ad_eq_ad : dg a b * ad c d = ad (a * c) (b * d) := Units.ext (by simp [dg, ad])
theorem antidiag_mul_diag : ad a b * dg c d = ad (a * d) (b * c) := Units.ext (by simp [dg, ad])
theorem ad_ad : ad a b * ad c d = dg (a * d) (b * c) := Units.ext (by simp [dg, ad])
end
def ind {R : Type} [CommRing R] (M : Fld) (s : G) (t : G → Rˣ) : Rep 2 R := fun g =>
  if g ∈ Gal M then dg (t g) (t (s * g * s⁻¹)) else ad (t (g * s)) (t (s * g))

theorem ind_hom {R : Type} [CommRing R] {t : G → Rˣ} (hQ : IsQuadraticExtensionFld F M) (hs : s ∈ Gal F) (hn : s ∉ Gal M) (sq : s * s = 1)
    (ht : IsHom (Gal M) t) : IsHom (Gal F) (ind M s t) := by
  have hi : s⁻¹ = s := inv_eq_of_mul_eq_one_left sq
  have ss : ∀ x, s * (s * x) = x := fun x => by rw [← mul_assoc, sq, one_mul]
  have cj := fun {x} (hx : x ∈ Gal M) => q_conj hQ hs hn hx
  intro g hg h hh
  by_cases a : g ∈ Gal M <;> by_cases b : h ∈ Gal M
  · have ab := (Gal M).mul_mem a b
    simp only [ind, if_pos a, if_pos b, if_pos ab, diag_mul_diag]
    rw [ht g a h b, show s * (g * h) * s⁻¹ = (s * g * s⁻¹) * (s * h * s⁻¹) by group, ht _ (cj a) _ (cj b)]
  · have hs1 := hQ.two _ hh _ hs b hn
    have hs2 := hQ.two _ hs _ hh hn b
    have ab : g * h ∉ Gal M := fun c => b (by simpa using (Gal M).mul_mem ((Gal M).inv_mem a) c)
    simp only [ind, if_pos a, if_neg b, if_neg ab, dg_mul_ad_eq_ad]
    rw [show g * h * s = g * (h * s) by group, ht g a _ hs1,
      show s * (g * h) = (s * g * s⁻¹) * (s * h) by group, ht _ (cj a) _ hs2]
  · have hs1 := hQ.two _ hg _ hs a hn
    have hs2 := hQ.two _ hs _ hg hn a
    have ab : g * h ∉ Gal M := fun c => a (by simpa using (Gal M).mul_mem c ((Gal M).inv_mem b))
    simp only [ind, if_neg a, if_pos b, if_neg ab, antidiag_mul_diag]
    rw [show g * h * s = (g * s) * (s * h * s) by simp [mul_assoc, ss], hi, ht _ hs1 _ (by simpa [hi] using cj b),
      show s * (g * h) = (s * g) * h by group, ht _ hs2 h b]
  · have ab := hQ.two _ hg _ hh a b
    have p1 := hQ.two _ hg _ hs a hn
    have p2 := hQ.two _ hs _ hg hn a
    have p3 := hQ.two _ hh _ hs b hn
    have p4 := hQ.two _ hs _ hh hn b
    simp only [ind, if_neg a, if_neg b, if_pos ab, ad_ad]
    rw [show g * h = (g * s) * (s * h) by simp [mul_assoc, ss], ht _ p1 _ p4, hi,
      show s * (g * s * (s * h)) * s = (s * g) * (h * s) by simp [mul_assoc, ss], ht _ p2 _ p3]
end Qd
end EllipticTateModule.TeichmullerQuadraticTwisting
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.TeichmullerQuadraticTwisting
variable {l : ℕ} [Fact l.Prime] {F M : Fld} {s g : G}

theorem padicCyclotomic_map_mul (a b : G) : ez l (a * b) = ez l a * ez l b := map_mul (cyclotomicCharacter Qb l) a.toRingEquiv b.toRingEquiv

theorem ex_s (hF : TR F) : ∃ s ∈ Gal F, IsComplexConjugation₄ s ∧ s * s = 1 ∧ ez l s = -1 := by
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have e := AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation (l := l) hc
  have sq := AutomorphicRepresentationsGL.La.complexConjugation_sq hc
  obtain ⟨φ, h⟩ := hc
  haveI := hF.1
  haveI := nf F
  have := hF.2
  refine ⟨c, mem_Gal.2 fun x hx => φ.injective ?_, ⟨φ, h⟩, sq, Units.ext ?_⟩
  · rw [h]
    exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp F.val.toRingHom)) ⟨x, hx⟩
  · have e' : algebraMap ℚ_[l] (Ql l) (((ez l c : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) = algebraMap ℚ_[l] (Ql l) (-1) := by
      rw [map_neg, map_one]; exact e
    have := (algebraMap ℚ_[l] (Ql l)).injective e'
    apply Subtype.ext
    simpa using this

theorem unitsToZMod_eq_one_of_dvd_sub_one {u : ℤ_[l]ˣ} (h : (l : ℤ_[l]) ^ 1 ∣ (u : ℤ_[l]) - 1) : um l u = 1 := by
  obtain ⟨y, hy⟩ := h
  refine Units.ext ?_
  show PadicInt.toZMod (u : ℤ_[l]) = 1
  have := congrArg PadicInt.toZMod hy
  rw [map_sub, map_one, pow_one, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, sub_eq_zero] at this
  exact this

theorem det_diag_units {R : Type} [CommRing R] (a b : Rˣ) : (dg a b).val.det = a * b := by simp [dg, Matrix.det_fin_two]
theorem ad_det {R : Type} [CommRing R] (a b : Rˣ) : (ad a b).val.det = -(a * b) := by simp [ad, Matrix.det_fin_two]

theorem induced_det_eq_cyclotomic_and_monomial {θ : G → ℤ_[l]ˣ} (hQ : IsQuadraticExtensionFld F M) (hs : s ∈ Gal F) (hn : s ∉ Gal M) (sq : s * s = 1) (es : ez l s = -1)
    (hθ : IsCMTypeCharacter F M θ) : IsOpenKernelHom (Gal F) (ind M s fun g => um l (θ g)) ∧
      (∀ g ∈ Gal F, (ind M s (fun g => um l (θ g)) g).val.det = um l (ez l g)) ∧
      Mon F M (fun g => um l (θ g)) (ind M s fun g => um l (θ g)) := by
  have hi : s⁻¹ = s := inv_eq_of_mul_eq_one_left sq
  have thom : IsHom (Gal M) fun g => um l (θ g) := fun a ha b hb => by
    beta_reduce; rw [hθ.cz.1 a ha b hb, map_mul]
  refine ⟨⟨ind_hom hQ hs hn sq thom, ?_⟩, fun g hg => ?_, 1, s, hs, hn, fun g hg => ⟨fun a => ?_, fun a => ?_⟩⟩
  · obtain ⟨N0, f0, h0⟩ := hθ.cz.2 1
    obtain ⟨N1, f1, h1⟩ := conj_fin N0 f0
    haveI := hQ.fd
    refine ⟨M ⊔ N1, inferInstance, fun g hg => ?_⟩
    have a : g ∈ Gal M := gal_anti le_sup_left hg.2
    have b : g ∈ Gal N1 := gal_anti le_sup_right hg.2
    have b' : g ∈ Gal N0 := by simpa using h1 1 g b
    simp only [ind, if_pos a]
    rw [unitsToZMod_eq_one_of_dvd_sub_one (h0 g ⟨a, b'⟩), unitsToZMod_eq_one_of_dvd_sub_one (h0 _ ⟨q_conj hQ hs hn a, h1 s g b⟩)]
    exact Units.ext (by simp [dg, Matrix.one_fin_two])
  · by_cases a : g ∈ Gal M
    · simp only [ind, if_pos a]
      rw [det_diag_units, ← Units.val_mul, ← map_mul, hθ.nrm s hs hn g a]
    · have p := hQ.two _ hg _ hs a hn
      simp only [ind, if_neg a]
      have e := hθ.nrm s hs hn _ p
      rw [show s * (g * s) * s⁻¹ = s * g by group, padicCyclotomic_map_mul, es] at e
      rw [ad_det, ← Units.val_mul, ← map_mul, e]
      simp [um]
  · rw [one_mul, inv_one, mul_one]; simp only [ind, if_pos a]; rfl
  · rw [one_mul, inv_one, mul_one]; simp only [ind, if_neg a]; exact ⟨rfl, rfl⟩

end EllipticTateModule.TeichmullerQuadraticTwisting
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.TeichmullerQuadraticTwisting

theorem ex_i : ∃ i : Qb, i ^ 2 = -1 := IsAlgClosed.exists_pow_nat_eq (-1 : Qb) (by norm_num)
def ii : Qb := ex_i.choose
theorem sqrtNegOne_sq : ii ^ 2 = -1 := ex_i.choose_spec
theorem sqrtNegOne_ne_zero : ii ≠ 0 := fun h => by have := sqrtNegOne_sq; rw [h] at this; norm_num at this

theorem E_D : E₁.Δ = 64 := by simp [E₁, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; norm_num

theorem ovr (k : Fld) [FiniteDimensional ℚ k] : IsEllipticCurveOver k E₁ :=
  ⟨inferInstance, k.zero_mem, k.zero_mem, k.zero_mem, k.neg_mem k.one_mem, k.zero_mem, by rw [E_D]; norm_num⟩

def uC : VariableChange Qb := ⟨Units.mk0 ii sqrtNegOne_ne_zero, 0, 0, 0⟩
theorem eq_uC_smul : E₁ = uC • E₁ := by
  have i4 : ii ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sqrtNegOne_sq]; norm_num
  ext <;> simp [variableChange_def, uC, E₁, i4]

theorem sc {W : WeierstrassCurve Qb} {x y x' y' : Qb} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (a : x = x') (b : y = y') : (.some x y h : Pt W) = .some x' y' h' := by
  subst a b; rfl

theorem ex_f (hP : T.PointMapAdditive) : ∃ f : Pt E₁ →+ Pt E₁, ∀ x y h, ∃ h', f (.some x y h) = .some (-x) (-ii * y) h' := by
  obtain ⟨e, he, -⟩ := (hP Qb Qb E₁).2 uC E₁ eq_uC_smul
  refine ⟨e.toAddMonoidHom, fun x y h => ?_⟩
  obtain ⟨h', e'⟩ := he x y h
  have e1 : (uC.u : Qb) ^ 2 * x + uC.r = -x := by
    show ii ^ 2 * x + 0 = -x; linear_combination x * sqrtNegOne_sq
  have e2 : (uC.u : Qb) ^ 3 * y + uC.u ^ 2 * uC.s * x + uC.t = -ii * y := by
    show ii ^ 3 * y + ii ^ 2 * 0 * x + 0 = -ii * y; linear_combination (ii * y) * sqrtNegOne_sq
  exact ⟨e1 ▸ e2 ▸ h', e'.trans (sc e1 e2)⟩

theorem act_some₃ (σ : G) {x y : Qb} (h : E₁.toAffine.Nonsingular x y) :
    ∃ h', act E₁ σ (.some x y h) = .some (σ x) (σ y) h' := by
  have m : E₁.map (σ : Qb →+* Qb) = E₁ := by ext <;> simp [E₁]
  have h' : E₁.toAffine.Nonsingular (σ x) (σ y) := by
    have := (Affine.map_nonsingular E₁.toAffine (f := (σ : Qb →+* Qb)) σ.injective x y).2 h
    have m' : E₁.toAffine.map (σ : Qb →+* Qb) = E₁.toAffine := m
    rw [m'] at this; exact this
  exact ⟨h', dif_pos h'⟩

variable {f : Pt E₁ →+ Pt E₁} (hf : ∀ x y h, ∃ h', f (.some x y h) = .some (-x) (-ii * y) h')
include hf

theorem f_sq (Q : Pt E₁) : f (f Q) = -Q := by
  cases Q with
  | zero => exact (congrArg f (map_zero f)).trans (map_zero f)
  | some x y h =>
    obtain ⟨h1, e1⟩ := hf x y h
    obtain ⟨h2, e2⟩ := hf _ _ h1
    rw [e1, e2, Affine.Point.neg_some]
    refine sc (neg_neg x) ?_
    simp [Affine.negY, E₁]
    linear_combination y * sqrtNegOne_sq

theorem comm_p (σ : G) (hσ : σ ii = ii) (Q : Pt E₁) : act E₁ σ (f Q) = f (act E₁ σ Q) := by
  cases Q with
  | zero => exact (congrArg (act E₁ σ) (map_zero f)).trans (map_zero f).symm
  | some x y h =>
    obtain ⟨h1, e1⟩ := hf x y h
    obtain ⟨h2, e2⟩ := act_some₃ σ h
    obtain ⟨h3, e3⟩ := act_some₃ σ h1
    obtain ⟨h4, e4⟩ := hf _ _ h2
    rw [e1, e3, e2, e4]
    exact sc (map_neg _ _) (by simp [hσ])

theorem comm_m (σ : G) (hσ : σ ii = -ii) (Q : Pt E₁) : act E₁ σ (f Q) = -f (act E₁ σ Q) := by
  cases Q with
  | zero =>
    show act E₁ σ (f 0) = -f (act E₁ σ 0)
    rw [map_zero]; exact (neg_eq_zero.2 (map_zero f)).symm
  | some x y h =>
    obtain ⟨h1, e1⟩ := hf x y h
    obtain ⟨h2, e2⟩ := act_some₃ σ h
    obtain ⟨h3, e3⟩ := act_some₃ σ h1
    obtain ⟨h4, e4⟩ := hf _ _ h2
    rw [e1, e3, e2, e4, Affine.Point.neg_some]
    exact sc (map_neg _ _) (by simp [hσ, Affine.negY, E₁])
end EllipticTateModule.TeichmullerQuadraticTwisting
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.TeichmullerQuadraticTwisting
variable {l : ℕ} [Fact l.Prime]

theorem dvd_iff (x : ℤ_[l]) : (l : ℤ_[l]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem la {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (A : Matrix (Fin 2) (Fin 2) K) (hA : A * A = -1)
    (hn : ∀ c : K, A ≠ c • 1) (b0 : K) (hc : A * !![-1, b0; 0, 1] = !![-1, b0; 0, 1] * A) :
    ∃ y : K, ∀ a b d : K, A * !![a, b; 0, d] = !![a, b; 0, d] * A → b = y * (a - d) := by
  have E := fun i j => congrFun (congrFun hc i) j
  have F := fun i j => congrFun (congrFun hA i) j
  have r0 : A 1 0 = 0 := by
    have := E 1 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    exact (mul_eq_zero.1 (show (2 : K) * A 1 0 = 0 by linear_combination -this)).resolve_left h2
  have f00 := F 0 0; have f11 := F 1 1; have f01 := F 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, r0] at f00 f11 f01
  have hpt : A 0 0 - A 1 1 ≠ 0 := fun e => by
    have p0 : A 0 0 ≠ 0 := fun z => by rw [z] at f00; norm_num at f00
    have q0 : A 0 1 = 0 := by
      have : A 0 1 * (2 * A 0 0) = 0 := by linear_combination f01 + A 0 1 * e
      exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero h2 p0)
    refine hn (A 0 0) (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [q0, r0] <;> linear_combination -e
  refine ⟨A 0 1 / (A 0 0 - A 1 1), fun a b d h => ?_⟩
  have := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, r0] at this
  field_simp
  linear_combination this

theorem diag_mod (hA : T.TA) {A : Type} [AddCommGroup A] {e : ℕ → Fin 2 → A} (hb : Bas l e) (hl : 2 < l)
    (f : A →+ A) (hff : ∀ Q, f (f Q) = -Q) (hns : ∀ m : ℤ, ¬ ∀ Q, l ^ 1 • Q = 0 → f Q = m • Q)
    {ρ : Rep 2 ℤ_[l]} {H : Subgroup G} (γ : G → A →+ A) (hγ : ∀ g ∈ H, Mx l e (γ g) (ρ g).val)
    (hc : ∀ g ∈ H, ∀ Q, γ g (f Q) = f (γ g Q)) (X : GL (Fin 2) ℤ_[l])
    (tri : ∀ g ∈ H, (X * ρ g * X⁻¹).val 1 0 = 0) {g₁ : G} (h1 : g₁ ∈ H) (h11 : (X * ρ g₁ * X⁻¹).val 1 1 = 1)
    (h00 : (X * ρ g₁ * X⁻¹).val 0 0 = -1) :
    ∃ X₂ : GL (Fin 2) (ZMod l), ∀ g ∈ H, (X₂ * md ρ g * X₂⁻¹).val =
      !![PadicInt.toZMod ((X * ρ g * X⁻¹).val 0 0), 0; 0, PadicInt.toZMod ((X * ρ g * X⁻¹).val 1 1)] := by
  obtain ⟨hex, -, hcomp, hsc, -⟩ := (hA l A).2 e hb
  obtain ⟨M, hM, -⟩ := hex f
  let φ := (PadicInt.toZMod (p := l)).mapMatrix (m := Fin 2)
  let Xb : GL (Fin 2) (ZMod l) := Matrix.GeneralLinearGroup.map PadicInt.toZMod X
  have key : ∀ g, (Xb * md ρ g * Xb⁻¹).val = φ (X * ρ g * X⁻¹).val := fun g => by
    rw [show Xb * md ρ g * Xb⁻¹ = Matrix.GeneralLinearGroup.map PadicInt.toZMod (X * ρ g * X⁻¹) by
      simp [Xb, md, map_mul, map_inv]]; rfl
  have h2 : (2 : ZMod l) ≠ 0 := fun z => by
    have : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast z
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 l).1 this); omega
  have c1 : ∀ g ∈ H, M * (ρ g).val = (ρ g).val * M := fun g hg =>
    (hex (f.comp (γ g))).unique (hcomp f (γ g) M _ hM (hγ g hg)).1 (by
      have := (hcomp (γ g) f _ M (hγ g hg) hM).1
      convert this using 2; funext Q; exact (hc g hg Q).symm)
  have c2 : φ M * φ M = -1 := by
    have := (hsc (f.comp f) (M * M) 1 (-1) (hcomp f f M M hM hM).1).1 (fun Q _ => by simp [hff])
    have z : φ (M * M - ((-1 : ℤ) : ℤ_[l]) • 1) = 0 := by
      ext i j; exact (dvd_iff _).1 (by simpa using this i j)
    rw [map_sub, sub_eq_zero] at z; rw [← map_mul, z]; simp
  have c3 : ∀ c : ZMod l, φ M ≠ c • 1 := fun c e => hns c.val ((hsc f M 1 c.val hM).2 fun i j => by
    rw [pow_one, dvd_iff]
    have := congrFun (congrFun e i) j
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply] at this
    rw [Matrix.sub_apply, map_sub, this]
    fin_cases i <;> fin_cases j <;> simp)
  have hxi : Xb.val * Xb⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hix : Xb⁻¹.val * Xb.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hxb : ∀ N, φ (X.val * N * X⁻¹.val) = Xb.val * φ N * Xb⁻¹.val := fun N => by
    simp only [map_mul]; rfl
  have kr : ∀ g, (Xb * md ρ g * Xb⁻¹).val = Xb.val * φ (ρ g).val * Xb⁻¹.val := fun g => by
    rw [key, Units.val_mul, Units.val_mul, hxb]
  obtain ⟨y, hy⟩ := la h2 (Xb.val * φ M * Xb⁻¹.val) (by
      simp only [mul_assoc]; rw [← mul_assoc Xb⁻¹.val, hix, one_mul, ← mul_assoc (φ M), c2]; simp [hxi])
    (fun c e => c3 c (by
      have : Xb⁻¹.val * (Xb.val * φ M * Xb⁻¹.val) * Xb.val = φ M := by
        simp only [mul_assoc]; rw [hix, mul_one, ← mul_assoc, hix, one_mul]
      rw [← this, e]; simp [hix]))
    (φ (X * ρ g₁ * X⁻¹).val 0 1) (by
      have e1 : !![-1, φ (X * ρ g₁ * X⁻¹).val 0 1; 0, 1] = Xb.val * φ (ρ g₁).val * Xb⁻¹.val := by
        have p00 : φ (X * ρ g₁ * X⁻¹).val 0 0 = -1 := show PadicInt.toZMod _ = _ by rw [h00, map_neg, map_one]
        have p10 : φ (X * ρ g₁ * X⁻¹).val 1 0 = 0 := show PadicInt.toZMod _ = _ by rw [tri g₁ h1, map_zero]
        have p11 : φ (X * ρ g₁ * X⁻¹).val 1 1 = 1 := show PadicInt.toZMod _ = _ by rw [h11, map_one]
        rw [← kr, key, Matrix.eta_fin_two (φ _), p00, p10, p11]; rfl
      rw [e1]; simp only [mul_assoc]
      rw [← mul_assoc Xb⁻¹.val, hix, one_mul, ← mul_assoc Xb⁻¹.val, hix, one_mul, ← mul_assoc (φ M), ← map_mul,
        c1 g₁ h1, map_mul, mul_assoc])
  let Y : GL (Fin 2) (ZMod l) := ⟨!![1, y; 0, 1], !![1, -y; 0, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩
  refine ⟨Y * Xb, fun g hg => ?_⟩
  rw [show Y * Xb * md ρ g * (Y * Xb)⁻¹ = Y * (Xb * md ρ g * Xb⁻¹) * Y⁻¹ by group, Units.val_mul, Units.val_mul]
  have hr := kr g
  rw [key, Matrix.eta_fin_two (φ _)] at hr
  have t0 : φ (X * ρ g * X⁻¹).val 1 0 = 0 := show PadicInt.toZMod _ = _ by rw [tri g hg, map_zero]
  rw [t0] at hr
  have := hy _ _ _ (by
    rw [hr]; simp only [mul_assoc]
    rw [← mul_assoc Xb⁻¹.val, hix, one_mul, ← mul_assoc Xb⁻¹.val, hix, one_mul, ← mul_assoc (φ M), ← map_mul,
      c1 g hg, map_mul, mul_assoc])
  rw [key, Matrix.eta_fin_two (φ _), t0, this]
  show !![1, y; 0, 1] * _ * !![1, -y; 0, 1] = _
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [φ] <;> ring
end EllipticTateModule.TeichmullerQuadraticTwisting
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.TeichmullerQuadraticTwisting
variable {l : ℕ} [Fact l.Prime]

theorem exO {P : Ideal Zb} (hP : P.IsMaximal) : ∃ O, IsValuationRingOf O P := by
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := (integralClosure ℤ Qb).toSubring) P hP.ne_top
  have a : ∀ x : Zb, O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff _).2 (h1 x.2)
  have b : ∀ x ∈ P, O.valuation (x : Zb) < 1 := fun x hx => (O.mem_nonunits_iff).1 (h2 ⟨x, hx, rfl⟩)
  refine ⟨O, fun x => ⟨h1 x.2, b x, fun h => by_contra fun hx => ?_⟩⟩
  obtain ⟨y, i, hi, e⟩ := hP.exists_inv hx
  have : O.valuation ((y : Qb) * x + i) < 1 := O.valuation.map_add_lt
    (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (a y) zero_le h) (b i hi)
  rw [show (y : Qb) * x + i = 1 from congrArg (fun z : Zb => (z : Qb)) e, map_one] at this
  exact this.false

theorem rdO (O : ValuationSubring Qb) : IsResidueEmbedding O.valuation (rs O) := by
  refine ⟨?_, fun x y a b => ?_, fun x y a b => ?_, fun x a => ?_⟩ <;>
    try simp only [O.valuation_le_one_iff] at *
  · rw [rs, dif_pos O.one_mem]; exact map_one _
  · rw [rs, rs, rs, dif_pos a, dif_pos b, dif_pos (O.add_mem _ _ a b), ← map_add]; rfl
  · rw [rs, rs, rs, dif_pos a, dif_pos b, dif_pos (O.mul_mem _ _ a b), ← map_mul]; rfl
  · rw [rs, dif_pos a, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]

theorem good (k : Fld) {P : Ideal Zb} (hP : P.IsMaximal) (h2 : (2 : Zb) ∉ P) : ∃ a, GoodAt k E₁ P a := by
  obtain ⟨O, h⟩ := exO hP
  have v2 : O.valuation ((2 : Zb) : Qb) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).2 (h 2).1) (not_lt.1 fun c => h2 ((h 2).2.2 c))
  refine ⟨_, O, 1, _, h, ⟨k.one_mem, k.zero_mem, k.zero_mem, k.zero_mem⟩, ⟨rdO O, ?_, rfl⟩, rfl⟩
  rw [one_smul]
  refine ⟨by simp [E₁], by simp [E₁], by simp [E₁], by simp [E₁], by simp [E₁], ?_⟩
  have c2 : ((2 : Zb) : Qb) = 2 := map_ofNat (algebraMap Zb Qb) 2
  rw [E_D, show (64 : Qb) = ((2 : Zb) : Qb) ^ 6 by rw [c2]; norm_num, map_pow, v2, one_pow]

theorem act_add (hP : T.PointMapAdditive) (σ : G) (A B : Pt E₁) : act E₁ σ (A + B) = act E₁ σ A + act E₁ σ B :=
  ((hP Qb Qb E₁).1 (σ : Qb →+* Qb) E₁ (by ext <;> simp [E₁])).2.1 A B
theorem act_inj (hP : T.PointMapAdditive) (σ : G) : Function.Injective (act E₁ σ) :=
  ((hP Qb Qb E₁).1 (σ : Qb →+* Qb) E₁ (by ext <;> simp [E₁])).1
def ga (hP : T.PointMapAdditive) (σ : G) : Pt E₁ →+ Pt E₁ := AddMonoidHom.mk' (act E₁ σ) (act_add hP σ)

theorem ex_conj : ∃ σ : G, σ ii = -ii := by
  obtain ⟨c, φ, h⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  refine ⟨c, φ.injective ?_⟩
  have hz : φ ii ^ 2 = -1 := by rw [← map_pow, sqrtNegOne_sq, map_neg, map_one]
  have : (φ ii - Complex.I) * (φ ii + Complex.I) = 0 := by linear_combination hz - Complex.I_sq
  rw [h, map_neg]
  rcases mul_eq_zero.1 this with e | e
  · rw [sub_eq_zero.1 e, Complex.conj_I]
  · rw [eq_neg_of_add_eq_zero_left e, map_neg, Complex.conj_I, neg_neg]

theorem det_conj_gl2 {R : Type} [CommRing R] (X Y : GL (Fin 2) R) : (X * Y * X⁻¹).val.det = Y.val.det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det _) (Matrix.det Y.val),
    mul_assoc, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, mul_one]

theorem chars {K : Type} [Field K] {H : Subgroup G} (D : G → GL (Fin 2) K) (hD : IsHom H D)
    (hd : ∀ g ∈ H, (D g).val 1 0 = 0 ∧ (D g).val 0 1 = 0) : ∃ χ χ' : G → Kˣ, IsHom H χ ∧ IsHom H χ' ∧
      ∀ g ∈ H, (χ g : K) = (D g).val 0 0 ∧ (χ' g : K) = (D g).val 1 1 := by
  have nz : ∀ g ∈ H, (D g).val 0 0 ≠ 0 ∧ (D g).val 1 1 ≠ 0 := fun g hg => by
    have := (Matrix.isUnit_iff_isUnit_det _).1 (D g).isUnit
    rw [Matrix.det_fin_two, (hd g hg).1, (hd g hg).2, mul_zero, sub_zero] at this
    exact ⟨left_ne_zero_of_mul this.ne_zero, right_ne_zero_of_mul this.ne_zero⟩
  let χ : G → Kˣ := fun g => if h : (D g).val 0 0 ≠ 0 then Units.mk0 _ h else 1
  let χ' : G → Kˣ := fun g => if h : (D g).val 1 1 ≠ 0 then Units.mk0 _ h else 1
  have s1 : ∀ g ∈ H, (χ g : K) = (D g).val 0 0 := fun g hg => by simp only [χ, dif_pos (nz g hg).1, Units.val_mk0]
  have s2 : ∀ g ∈ H, (χ' g : K) = (D g).val 1 1 := fun g hg => by simp only [χ', dif_pos (nz g hg).2, Units.val_mk0]
  refine ⟨χ, χ', fun a ha b hb => Units.ext ?_, fun a ha b hb => Units.ext ?_, fun g hg => ⟨s1 g hg, s2 g hg⟩⟩
  · rw [Units.val_mul, s1 _ (H.mul_mem ha hb), s1 a ha, s1 b hb, hD a ha b hb, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, (hd b hb).1, mul_zero, add_zero]
  · rw [Units.val_mul, s2 _ (H.mul_mem ha hb), s2 a ha, s2 b hb, hD a ha b hb, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, (hd a ha).1, zero_mul, zero_add]
end EllipticTateModule.TeichmullerQuadraticTwisting
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule
open TeichmullerQuadraticTwisting
theorem theta (hG : T.GrunwaldWangUnramified) (_hI : T.AbelianInertiaImages) : T.TwistToPrescribedValues := by
  intro l _ F M ψ S φ α B hF hQ hcc hz hl hB hψ hS
  obtain ⟨s, hs, hcs, sq, es⟩ := ex_s (l := l) hF
  have hn := hcc s hcs
  obtain ⟨T, hT⟩ := ex_T (l := l)
  haveI := hQ.fd
  haveI := hF.1
  have hMF := gal_anti hQ.le
  have sameS : ∀ P ∈ S, ∀ Q ∈ S, ∀ g ∈ Gal F, Q = g • P → P = Q ∧ g ∈ Gal M := fun P hP Q hq g hg e => by
    obtain ⟨-, -, h3, -, -, h6⟩ := hS P hP
    have pq := h6 Q hq ⟨g, hg, e⟩
    exact ⟨pq, h3 ⟨MulAction.mem_stabilizer_iff.2 (e.symm.trans pq.symm), hg⟩⟩
  have offS : ∀ P ∈ S, ∀ Q ∈ S, ∀ g ∈ Gal M, s • Q ≠ g • P := fun P hP Q hq g hg e => by
    have e' : Q = (s⁻¹ * g) • P := by rw [mul_smul, ← e, inv_smul_smul]
    have := (sameS P hP Q hq _ ((Gal F).mul_mem ((Gal F).inv_mem hs) (hMF hg)) e').2
    exact hn (by simpa using (Gal M).inv_mem ((Gal M).mul_mem this ((Gal M).inv_mem hg)))
  have hnS : ∀ Q ∈ S, s • Q ∉ S := fun Q hq c => offS _ c Q hq 1 (Gal M).one_mem (by simp)
  let c : Ideal Zb → (ZMod l)ˣ := fun P => if P ∈ S then α P / um l (ψ (φ P)) else 1
  have hc1 : ∀ P ∈ S, c P = α P / um l (ψ (φ P)) := fun P h => if_pos h
  have hc2 : ∀ Q ∈ S, c (s • Q) = 1 := fun Q h => if_neg (hnS Q h)
  have card : Nat.card (ZMod l)ˣ = l - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hl1 : 1 ≤ l := (Fact.out : l.Prime).one_lt.le
  obtain ⟨χ, hχ, hu, hv⟩ := hG M (ZMod l)ˣ (S ∪ S.image (s • ·)) c B hQ.fd hcc (by rwa [card]) (by
    intro P hP
    rcases Finset.mem_union.1 hP with a | a
    · obtain ⟨m, o, -, -, q, -⟩ := hS P a
      refine ⟨m, o, ?_, fun P' hP' => ?_⟩
      · rcases q with q | q
        · exact Or.inl (by rwa [hc1 P a])
        · refine Or.inr fun c' => ?_
          rw [card] at c'
          have : (1 : Zb) ∈ P := by
            have e : (1 : Zb) = (l : Zb) - ((l - 1 : ℕ) : Zb) := by
              rw [Nat.cast_sub hl1]; simp
            rw [e]; exact P.sub_mem q c'
          exact m.ne_top ((Ideal.eq_top_iff_one _).2 this)
      · rintro ⟨g, hg, e⟩
        rcases Finset.mem_union.1 hP' with b | b
        · exact (sameS P a P' b g (hMF hg) e).1
        · obtain ⟨Q, hq, rfl⟩ := Finset.mem_image.1 b
          exact absurd e (offS P a Q hq g hg)
    · obtain ⟨Q, hq, rfl⟩ := Finset.mem_image.1 a
      obtain ⟨m, o, -⟩ := hS Q hq
      refine ⟨WeilDeligneTheory.smul_max m s, by rwa [off_smul], Or.inl (by rw [hc2 Q hq]; exact IsSquare.one), fun P' hP' => ?_⟩
      rintro ⟨g, hg, e⟩
      rcases Finset.mem_union.1 hP' with b | b
      · exact absurd (by rw [e, inv_smul_smul]) (offS P' b Q hq g⁻¹ ((Gal M).inv_mem hg))
      · obtain ⟨Q', hq', rfl⟩ := Finset.mem_image.1 b
        have e' : Q' = (s⁻¹ * g * s) • Q := by
          rw [mul_smul, mul_smul, ← e, inv_smul_smul]
        have := (sameS Q hq Q' hq' _ ((Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hs) (hMF hg)) hs) e').1
        rw [this])
  have hθ := cm_tw T hQ hs hn hl hB hψ hχ hu
  obtain ⟨i1, i2, i3⟩ := induced_det_eq_cyclotomic_and_monomial hQ hs hn sq es hθ
  refine ⟨_, _, hθ, fun P hP ho g hg => ?_, fun P hP => ?_, i1, i2, i3⟩
  · beta_reduce; rw [tw_unr hQ hs hn hu hP ho hg, map_one, mul_one]
  · obtain ⟨m, -, h3, h4, -, -⟩ := hS P hP
    haveI := m
    haveI := WeilDeligneTheory.smul_max m s
    have f1 : IsFrob M P (φ P) := frob_up hQ.le h3 h4
    have hl' : loc F (s • P) ≤ Gal M := fun g hg => by
      have a : s⁻¹ * g * s ∈ Gal M := h3 ⟨MulAction.mem_stabilizer_iff.2 (by
        rw [mul_smul, mul_smul, MulAction.mem_stabilizer_iff.1 hg.1, inv_smul_smul]),
        (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hs) hg.2) hs⟩
      simpa [mul_assoc] using q_conj hQ hs hn a
    have f2 : IsFrob M (s • P) (s * φ P * s⁻¹) := frob_up hQ.le hl' (frob_conj hs h4)
    have v1 := hv P (Finset.mem_union_left _ hP) _ f1
    have v2 := hv (s • P) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP)) _ f2
    simp only [map_mul, hT]
    rw [tw, v1, v2, hc1 P hP, hc2 P hP, div_one, mul_div_cancel]

theorem e1s (hP : T.PointMapAdditive) (_h3 : T.N3) (hA : T.TA) (hX : T.TateModuleExistence) (_hB : T.GoodReductionBasics) (hD : T.TateDeterminantCyclotomic) (hO : T.OrdinaryUnramifiedQuotient) (h5 : T.FiveTorsionSplitOrdinary)
    (hI : T.AbelianInertiaImages) : T.E1S := by
  have tb := (hX ⊥ E₁ (ovr ⊥)).2.2.2.1 5 (by norm_num)
  haveI := tb.1
  have fi : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ii}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ii)
  refine ⟨ovr ⊥, fun P hP h2 => good ⊥ hP h2, 5, IntermediateField.adjoin ℚ {ii} ⊔ tf ⊥ E₁ 5, inferInstance,
    fun l _ k P hC hN hk fk hm hlP => ?_⟩
  haveI := fk
  have lp : l.Prime := Fact.out
  have two : (2 : Zb) ∉ P := fun c => by
    obtain ⟨m, hm'⟩ := lp.odd_of_ne_two (by omega)
    have : (l : Zb) - 2 * m = 1 := by rw [hm']; push_cast; ring
    exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (this ▸ P.sub_mem hlP (P.mul_mem_right _ c)))
  obtain ⟨a, ha⟩ := good k hm two
  have hDk : Dec P ≤ Gal k := hk P hm hlP
  have hi : ∀ g ∈ Dec P, g ii = ii := fun g hg =>
    mem_Gal.1 (gal_anti le_sup_left (hN P hm hlP hg)) ii (IntermediateField.mem_adjoin_simple_self ℚ ii)
  have sp : SplC l (tf k E₁ 5) := fun Q hQ hlQ g hg => ((hX k E₁ (ovr k)).2.2.2.1 5 (by norm_num)).2.2 g |>.2
    ⟨hk Q hQ hlQ hg, ((tb.2.2 g).1 (gal_anti le_sup_right (hN Q hQ hlQ hg))).2⟩
  obtain ⟨-, hna, -⟩ := h5 k E₁ l P a (ovr k) lp (by omega) sp hm hlP ha
  obtain ⟨⟨e₀, ρ₀, hT₀⟩, hall⟩ := (hX k E₁ (ovr k)).2.2.2.2 l
  obtain ⟨X, tri, i11, -⟩ := hO l k E₁ e₀ ρ₀ P a (ovr k) hT₀ hm ha hlP hna
  obtain ⟨hρ, -, htf, hiso⟩ := hall e₀ ρ₀ hT₀
  obtain ⟨g₁, hg₁, e₁⟩ := hI.2.1 l P hm hlP (-1)
  have g1k : g₁ ∈ Ine P ⊓ Gal k := ⟨hg₁, hDk (Ine_le_Dec P hg₁)⟩
  have h00 : (X * ρ₀ g₁ * X⁻¹).val 0 0 = -1 := by
    have := det_conj_gl2 X (ρ₀ g₁)
    have e' : ((cyclotomicCharacter Qb l g₁.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) = -1 := by
      have := congrArg Units.val e₁; simpa [ez] using this
    rw [hD l k E₁ e₀ ρ₀ (ovr k) hT₀ g₁ g1k.2, Matrix.det_fin_two, tri g₁ ⟨Ine_le_Dec P hg₁, g1k.2⟩, i11 g₁ g1k, e'] at this
    simpa using this
  obtain ⟨f, hf⟩ := ex_f hP
  have hns : ∀ m : ℤ, ¬ ∀ Q, l ^ 1 • Q = 0 → f Q = m • Q := fun m h => by
    obtain ⟨σ, hσ⟩ := ex_conj
    have t0 : l ^ 1 • e₀ 1 0 = 0 := by rw [pow_one, hT₀.1.succ 0 0, hT₀.1.zero]
    have t1 : l ^ 1 • ga hP σ (e₀ 1 0) = 0 := by rw [← map_nsmul, t0, map_zero]
    have c := comm_m hf σ hσ (e₀ 1 0)
    rw [h _ t0] at c
    change ga hP σ (m • e₀ 1 0) = -f (ga hP σ (e₀ 1 0)) at c
    rw [h _ t1, map_zsmul] at c
    have d1 : (2 * m) • e₀ 1 0 = 0 := act_inj hP σ (by
      change ga hP σ _ = ga hP σ 0
      rw [map_zero, map_zsmul, two_mul, add_zsmul]; exact eq_neg_iff_add_eq_zero.1 c)
    have d2 : (m * m + 1) • e₀ 1 0 = 0 := by
      have := f_sq hf (e₀ 1 0)
      rw [h _ t0, map_zsmul, h _ t0, smul_smul] at this
      rw [add_zsmul, one_zsmul, this, neg_add_cancel]
    have d3 : (2 : ℤ) • e₀ 1 0 = 0 := by
      rw [show (2 : ℤ) = 2 * (m * m + 1) - m * (2 * m) by ring, sub_zsmul, ← smul_smul, d2, ← smul_smul, d1]; simp
    have := hT₀.1.free 1 ![2, 0] (by simp [Fin.sum_univ_two, d3]) 0
    have : (l : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) (by simpa using this)
    omega
  obtain ⟨X₂, hX₂⟩ := diag_mod hA hT₀.1 (by omega) f (f_sq hf) hns (H := Dec P) (ga hP) (fun g hg => hT₀.2 g (hDk hg))
    (fun g hg Q => comm_p hf g (hi g hg) Q) X (fun g hg => tri g ⟨hg, hDk hg⟩) (Ine_le_Dec P hg₁) (i11 g₁ g1k) h00
  let D : G → GL (Fin 2) (ZMod l) := fun g => X₂ * md ρ₀ g * X₂⁻¹
  have hmd : IsHom (Gal k) (md ρ₀) := fun a ha b hb => by simp only [md, hρ a ha b hb, map_mul]
  obtain ⟨χ, χ', c1, c2, c3⟩ := chars (H := Dec P) D
    (fun a ha b hb => by simp only [D, hmd a (hDk ha) b (hDk hb)]; group)
    (fun g hg => by have := hX₂ g hg; simp only [D]; rw [this]; simp)
  have one : ∀ g ∈ Gal (tf k E₁ (l ^ 1)), g ∈ Gal k → md ρ₀ g = 1 := fun g hg hgk => Units.ext (by
    ext i j
    have := (dvd_iff _).1 (by simpa using (htf 1 g hgk).1 hg i j)
    rw [map_sub, sub_eq_zero] at this
    change PadicInt.toZMod ((ρ₀ g).val i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) i j
    rw [this]; fin_cases i <;> fin_cases j <;> simp)
  have fN := ((hX k E₁ (ovr k)).2.2.2.1 (l ^ 1) (by positivity)).1
  have triv : ∀ g ∈ Dec P ⊓ Gal (tf k E₁ (l ^ 1)), D g = 1 := fun g hg => by
    simp only [D, one g hg.2 (hDk hg.1), mul_one, mul_inv_cancel]
  have dd : ∀ g ∈ Dec P, (D g).val = !![(D g).val 0 0, 0; 0, (D g).val 1 1] := fun g hg => by
    have := hX₂ g hg; simp only [D]; rw [this]; simp
  refine ⟨χ, χ', fun g => dg (χ g) (χ' g), ⟨c1, _, fN, fun g hg => Units.ext (by rw [(c3 g hg.1).1, triv g hg]; simp)⟩,
    ⟨c2, _, fN, fun g hg => Units.ext (by rw [(c3 g hg.1).2, triv g hg]; simp)⟩, fun g hg => Units.ext ?_,
    fun g hg => Units.ext ?_, fun g => rfl, fun e ρ hT => ?_⟩
  · rw [Units.val_mul, (c3 g hg).1, (c3 g hg).2]
    calc (D g).val 0 0 * (D g).val 1 1 = (D g).val.det := by rw [Matrix.det_fin_two, dd g hg]; simp
      _ = PadicInt.toZMod (ρ₀ g).val.det := by rw [det_conj_gl2]; exact (RingHom.map_det _ _).symm
      _ = um l (ez l g) := by rw [hD l k E₁ e₀ ρ₀ (ovr k) hT₀ g (hDk hg)]; rfl
  · have hg' := Ine_le_Dec P hg
    have := hX₂ g hg'
    rw [(c3 g hg').2]; simp only [D]; rw [this]; simp [i11 g ⟨hg, hDk hg'⟩]
  · obtain ⟨Y, hY⟩ := (hall e ρ hT).2.2.2 e₀ ρ₀ hT₀
    refine ⟨X₂ * Matrix.GeneralLinearGroup.map PadicInt.toZMod Y, fun h hh => Units.ext ?_⟩
    have : X₂ * Matrix.GeneralLinearGroup.map PadicInt.toZMod Y * md ρ h *
        (X₂ * Matrix.GeneralLinearGroup.map PadicInt.toZMod Y)⁻¹ = D h := by
      simp only [D, md, hY h (hDk hh), map_mul, map_inv]; group
    rw [this, dd h hh]
    show !![(χ h : ZMod l), 0; 0, χ' h] = _
    rw [(c3 h hh).1, (c3 h hh).2]
end EllipticTateModule
end
end
