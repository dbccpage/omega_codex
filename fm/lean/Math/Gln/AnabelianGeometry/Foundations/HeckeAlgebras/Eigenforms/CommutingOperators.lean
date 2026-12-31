import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Eigenforms.MassByDegree
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Eigenforms.SatakeParameters
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

variable (ka K Om k) in
def CuspidalFunctions : Submodule Om (Fam ka K k → Om) where
  carrier := {φ | (∀ g, ¬ IsAdelicFamily g → φ g = 0) ∧ ∀ j, 0 < j → j < k → ∀ g, IsAdelicFamily g → ∃ D₀ : B.HDiv ka K, ∀ D ≤ D₀, ∀ R, FunctionFieldLFunctionRoots.IsRep D R →
    ∀ nu : (Fin k × Fin k → R) → Fam ka K k, (∀ u, IsParabolicUnipotentBlock j (fun ab => (u ab).1) (nu u)) → ∑ u, φ (nu u * g) = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ _ => ⟨0, by simp⟩⟩
  add_mem' := fun a b => ⟨fun g h => by simp [a.1 g h, b.1 g h], fun j h h' g hg => by
    obtain ⟨D, x⟩ := a.2 j h h' g hg
    obtain ⟨D', y⟩ := b.2 j h h' g hg
    exact ⟨D ⊓ D', fun E hE R hR nu hn => by
      simp [Finset.sum_add_distrib, x E (hE.trans inf_le_left) R hR nu hn, y E (hE.trans inf_le_right) R hR nu hn]⟩⟩
  smul_mem' := fun c f a => ⟨fun g h => by simp [a.1 g h], fun j h h' g hg => (a.2 j h h' g hg).imp fun D x E hE R hR nu hn => by
    simp [← Finset.mul_sum, x E hE R hR nu hn]⟩

theorem comp_mem_cuspidalFunctions {f : Fam ka K k → Om} (a : f ∈ CuspidalFunctions ka K Om k) (L : Om →+ Om) : (fun g => L (f g)) ∈ CuspidalFunctions ka K Om k :=
  ⟨fun g h => by simp [a.1 g h], fun j h h' g hg => (a.2 j h h' g hg).imp fun D x E hE R hR nu hn => by
    simp only [← map_sum, x E hE R hR nu hn, map_zero]⟩

theorem mul_right_mem_cuspidalFunctions {f : Fam ka K k → Om} (a : f ∈ CuspidalFunctions ka K Om k) {y : Fam ka K k} (hy : IsAdelicFamily y) : (fun g => f (g * y)) ∈ CuspidalFunctions ka K Om k :=
  ⟨fun g h => a.1 _ (mt ((AdelicSubgroup ka K k).mul_mem_cancel_right hy).1 h), fun j h h' g hg => by
    simpa only [mul_assoc] using a.2 j h h' _ (adelic_mul hg hy)⟩

variable (Om) in
def InvariantCuspidalFunctions (Γ J : Subgroup (Fam ka K k)) : Submodule Om (Fam ka K k → Om) where
  carrier := {φ | φ ∈ CuspidalFunctions ka K Om k ∧ IsBiInvariant₂ Γ J φ}
  zero_mem' := ⟨zero_mem _, fun _ _ _ _ _ => rfl⟩
  add_mem' := fun a b => ⟨add_mem a.1 b.1, fun g x hx h hh => congrArg₂ (· + ·) (a.2 g x hx h hh) (b.2 g x hx h hh)⟩
  smul_mem' := fun c _ a => ⟨Submodule.smul_mem _ c a.1, fun g x hx h hh => congrArg (c * ·) (a.2 g x hx h hh)⟩

variable {Γ J : Subgroup (Fam ka K k)} {N : B.HDiv ka K} {f : Fam ka K k → Om} {V : P ka K}
theorem central_translate_mem_invariantCuspidalFunctions (a : f ∈ InvariantCuspidalFunctions Om Γ J) {y : Fam ka K k} (hy : IsAdelicFamily y) (hc : y ∈ Subgroup.center _) : (fun g => f (g * y)) ∈ InvariantCuspidalFunctions Om Γ J :=
  ⟨mul_right_mem_cuspidalFunctions a.1 hy, fun g x hx h hh => by
    show f _ = f _
    rw [← a.2 (g * y) x hx h hh, mul_assoc, Subgroup.mem_center_iff.1 hc h]; simp only [mul_assoc]⟩

theorem hk_mem_invariantCuspidalFunctions (a : f ∈ InvariantCuspidalFunctions Om Γ J) {Y : Set (Fam ka K k)} (hb : ∀ y ∈ Y, ∀ h ∈ J, h * y ∈ Y ∧ y * h ∈ Y) (hY : {c : Fam ka K k ⧸ J | c.out ∈ Y}.Finite)
    (hA : ∀ y ∈ Y, IsAdelicFamily y) : hk J Y f ∈ InvariantCuspidalFunctions Om Γ J := by
  refine ⟨?_, hecke_operator_invariant hb a.2⟩
  have : hk J Y f = ∑ c ∈ hY.toFinset, fun g => f (g * c.out) := funext fun g => by rw [hecke_operator_eq_sum hY, Finset.sum_apply]
  rw [this]
  exact sum_mem fun c hc => mul_right_mem_cuspidalFunctions a.1 (hA _ (hY.mem_toFinset.1 hc))

theorem cuspForm_of_mem_invariantCuspidal (hN : 0 ≤ N) (gJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel N h) {z} (a : f ∈ InvariantCuspidalFunctions Om (RationalTimesCentralPowers z) J) : IsCuspFormWithoutCentralCharacter N f ∧ ∀ g, f (z.1 * g) = f g :=
  ⟨⟨hN, fun g _ γ => by simpa using a.2 g _ (const_mem_rationalTimesCentralPowers z γ) 1 (one_mem _), fun g h _ hh => by simpa using a.2 g 1 (one_mem _) h ((gJ h).2 hh), a.1.2⟩,
    fun g => by simpa using a.2 g z.1 ⟨1, 1, by rw [zpow_one]; exact (one_mul _).symm⟩ 1 (one_mem _)⟩

theorem ite_ad_mem_invariantCuspidalFunctions (gJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel N h) (gc : ∀ γ, IsAdelicFamily (cst γ : Fam ka K k)) (hu : ∀ j u, AdV u → IsAdelicFamily (uj j u : Fam ka K k)) {z : Subgroup.center (Fam ka K k)} (az : IsAdelicFamily z.1)
    (a : IsCuspFormWithoutCentralCharacter N f) (b : ∀ g, IsAdelicFamily g → f (z.1 * g) = f g) : (fun g => if IsAdelicFamily g then f g else 0) ∈ InvariantCuspidalFunctions Om (RationalTimesCentralPowers z) J := by
  have zm : ∀ m : ℤ, z.1 ^ m ∈ AdelicSubgroup ka K k := zpow_mem az
  refine ⟨⟨fun g h => if_neg h, fun j h h' g hg => (a.2.2.2 j h h' g hg).imp fun D x E hE R hR nu hn => ?_⟩, ?_⟩
  · rw [← x E hE R hR nu hn]
    refine Finset.sum_congr rfl fun u _ => if_pos (adelic_mul ?_ hg)
    convert hu j (fun ab => (u ab).1) fun ab => hR.1 _ (u ab).2
    funext V
    have e : (Matrix.of fun a b : Fin k => if a = b then 1 else if (a : ℕ) < j ∧ j ≤ b then (u (a, b)).1 V else 0) = (nu u V).val := by
      ext a b; exact (hn u V a b).symm
    rw [uj, e, gl, dif_pos (by rw [det_eq_one_of_un (hn u)]; exact one_ne_zero)]
    exact Units.ext rfl
  · rintro g _ ⟨γ, m, rfl⟩ h hh
    replace hh := (gJ h).1 hh
    refine if_ctx_congr (((AdelicSubgroup ka K k).mul_mem_cancel_right (ad_of_forall_mem_Kx fun V => (hh V).1)).trans
      ((AdelicSubgroup ka K k).mul_mem_cancel_left (mul_mem (gc γ) (zm m)))) (fun hg => ?_) fun _ => rfl
    rw [a.2.2.1 _ h (adelic_mul (adelic_mul (gc γ) (zm m)) hg) hh, mul_assoc, a.2.1 _ (adelic_mul (zm m) hg)]
    have st : ∀ m : ℤ, f (z.1 ^ (m + 1) * g) = f (z.1 ^ m * g) := fun m => by
      rw [add_comm, zpow_one_add, mul_assoc, b _ (adelic_mul (zm m) hg)]
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => rw [st, ih]
    | pred i ih => rw [← st, sub_add_cancel, ih]

abbrev LocalInclusionAtPlace (k : ℕ) (V : P ka K) : GL (Fin k) K →* Fam ka K k := MonoidHom.mulSingle (fun _ => GL (Fin k) K) V

theorem localInclusion_mem_iff_cong (gJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel N h) (x) : LocalInclusionAtPlace k V x ∈ J ↔ Cong V (N V) x := by
  rw [gJ]
  refine ⟨fun h => by simpa using h V, fun h W => ?_⟩
  by_cases e : W = V
  · subst e; simpa using h
  · simpa [e] using cong_one₂ W _

theorem localInclusion_mem_iff_mem_Kg (gJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel N h) (hV : N V = 0) (x) : LocalInclusionAtPlace k V x ∈ J ↔ x ∈ Lo.IntegralGeneralLinearSubgroup V.1 k :=
  (localInclusion_mem_iff_cong gJ x).trans ⟨fun h => h.1, fun h => hV ▸ cong_zero_of_mem_Kx h⟩

variable (J V) in
def AdelicHeckeDoubleCoset (π : Kˣ) (j : ℕ) : Set (Fam ka K k) := {y | y V ∈ LocalHeckeDoubleCoset V.1 π k j ∧ ∀ W, W ≠ V → LocalInclusionAtPlace k W (y W) ∈ J}

variable {π : Kˣ} {i j : ℕ}
theorem ad_of_mem_adelicHeckeDoubleCoset (gJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel N h) : ∀ y ∈ AdelicHeckeDoubleCoset J V π j, IsAdelicFamily y := fun _ hy =>
  (Set.finite_singleton V).subset fun W hW => by_contra fun e => hW ((localInclusion_mem_iff_cong gJ _).1 (hy.2 W e)).1

theorem mul_mem_adelicHeckeDoubleCoset (gJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel N h) : ∀ y ∈ AdelicHeckeDoubleCoset J V π j, ∀ h ∈ J, h * y ∈ AdelicHeckeDoubleCoset J V π j ∧ y * h ∈ AdelicHeckeDoubleCoset J V π j := fun y hy h hh => by
  replace hh := (gJ h).1 hh
  refine ⟨⟨by simpa using mul_mul_mem_localHeckeDoubleCoset hy.1 (hh V).1 (one_mem _), fun W e => ?_⟩, by simpa using mul_mul_mem_localHeckeDoubleCoset hy.1 (one_mem _) (hh V).1, fun W e => ?_⟩ <;>
    rw [Pi.mul_apply, map_mul]
  exacts [mul_mem ((localInclusion_mem_iff_cong gJ _).2 (hh W)) (hy.2 W e), mul_mem (hy.2 W e) ((localInclusion_mem_iff_cong gJ _).2 (hh W))]

theorem inv_mem_adelicHeckeDoubleCoset_iff (e : i + j = k) (y) : y⁻¹ ∈ AdelicHeckeDoubleCoset J V π i ↔ LocalInclusionAtPlace k V (Lo.pw π 1) * y ∈ AdelicHeckeDoubleCoset J V π j := by
  refine and_congr (by simpa using inv_mem_localHeckeDoubleCoset_iff e (y V)) (forall₂_congr fun W h => ?_)
  rw [Pi.inv_apply, map_inv, inv_mem_iff, Pi.mul_apply, show LocalInclusionAtPlace k V (Lo.pw π 1) W = 1 from Pi.mulSingle_eq_of_ne h _, one_mul]

theorem mem_adelicHeckeDoubleCoset_iff_exists_local (gJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel N h) (hV : N V = 0) (y) : y ∈ AdelicHeckeDoubleCoset J V π j ↔ ∃ x ∈ LocalHeckeDoubleCoset V.1 π k j, (1 * LocalInclusionAtPlace k V x)⁻¹ * y ∈ J := by
  refine ⟨fun h => ⟨_, h.1, (gJ _).2 fun W => ?_⟩, fun ⟨x, hx, h⟩ => ?_⟩
  · by_cases e : W = V
    · subst e; simpa using cong_one₂ W _
    · simpa [e] using (localInclusion_mem_iff_cong gJ _).1 (h.2 W e)
  · have := (mul_mem_adelicHeckeDoubleCoset (V := V) (π := π) (j := j) gJ (LocalInclusionAtPlace k V x) ⟨by simpa using hx, fun W e => by simp [e]⟩ _ h).2
    rwa [one_mul, mul_inv_cancel_left] at this

theorem hk_adelicHeckeDoubleCoset_eq_tj (gJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel N h) (hV : N V = 0) (hf : IsBiInvariant₂ Γ J f) (g x) :
    hk J (AdelicHeckeDoubleCoset J V π j) f (g * LocalInclusionAtPlace k V x) = Lo.LocalHeckeOperator₄ V.1 π j (fun x => f (g * LocalInclusionAtPlace k V x)) x := by
  have := hecke_operator_comap _ _ (localInclusion_mem_iff_mem_Kg gJ hV) 1 _ _ (fun y hy h hh => by simpa using mul_mul_mem_localHeckeDoubleCoset hy (one_mem _) hh) (mem_adelicHeckeDoubleCoset_iff_exists_local (π := π) (j := j) gJ hV) f hf g x
  rwa [inv_one, mul_one] at this

theorem finite_cosets_adelicHeckeDoubleCoset (gJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel N h) (hV : N V = 0) (h : {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 k | c.out ∈ LocalHeckeDoubleCoset V.1 π k j}.Finite) :
    {c : Fam ka K k ⧸ J | c.out ∈ AdelicHeckeDoubleCoset J V π j}.Finite :=
  (bijOn_cosets_translate _ _ (localInclusion_mem_iff_mem_Kg gJ hV) 1 _ _ (fun y hy h hh => by simpa using mul_mul_mem_localHeckeDoubleCoset hy (one_mem _) hh) (mem_adelicHeckeDoubleCoset_iff_exists_local gJ hV)).finite_iff_finite.1 h

omit [Field Om] in
theorem rightInvariant_localInclusion (gJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel N h) (hV : N V = 0) (hf : IsBiInvariant₂ Γ J f) (g) : Lo.IsRightIntegralInvariant₄ V.1 fun x => f (g * LocalInclusionAtPlace k V x) := fun x h hh => by
  have := hf (g * LocalInclusionAtPlace k V x) 1 (one_mem _) _ ((localInclusion_mem_iff_mem_Kg gJ hV h).2 hh)
  rwa [one_mul, mul_assoc, ← map_mul] at this

theorem hk_adelicHeckeDoubleCoset_comm (gJ : ∀ h, h ∈ J ↔ IsInPrincipalCongruenceLevel N h) {W} {π'} (hV : N V = 0) (hW : N W = 0) (e : V ≠ W) (hf : IsBiInvariant₂ Γ J f) (h : {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 k | c.out ∈ LocalHeckeDoubleCoset V.1 π k i}.Finite)
    (h' : {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup W.1 k | c.out ∈ LocalHeckeDoubleCoset W.1 π' k j}.Finite) :
    hk J (AdelicHeckeDoubleCoset J V π i) (hk J (AdelicHeckeDoubleCoset J W π' j) f) = hk J (AdelicHeckeDoubleCoset J W π' j) (hk J (AdelicHeckeDoubleCoset J V π i) f) := by
  have s : ∀ {V π j} (hV : N V = 0) (h : {c : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 k | c.out ∈ LocalHeckeDoubleCoset V.1 π k j}.Finite) {f : Fam ka K k → Om}, IsBiInvariant₂ Γ J f → ∀ g,
      hk J (AdelicHeckeDoubleCoset J V π j) f g = ∑ c ∈ h.toFinset, f (g * LocalInclusionAtPlace k V c.out) := fun hV h f hf g => by
    simpa only [map_one, mul_one, one_mul] using (hk_adelicHeckeDoubleCoset_eq_tj gJ hV hf g 1).trans ((congrFun (tj_eq_hk_localHeckeDoubleCoset _ _) _).trans (hecke_operator_eq_sum h _ _))
  funext g
  rw [s hV h (hecke_operator_invariant (mul_mem_adelicHeckeDoubleCoset gJ) hf), s hW h' (hecke_operator_invariant (mul_mem_adelicHeckeDoubleCoset gJ) hf)]
  simp only [s hV h hf, s hW h' hf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [mul_assoc, mul_assoc]
  exact congrArg (fun x => f (g * x)) (Pi.mulSingle_commute (f := fun _ => GL (Fin k) K) e _ _).eq
end PadicSections.G.FunctionFieldLanglands.B2
