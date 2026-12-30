import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.NeatLatticeStabilisers
noncomputable section
open scoped Classical
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.CongruenceSubgroupHomology
open CategoryTheory ArtinSoluble.L.Op.FiniteDomination
open ArtinSoluble.Z.K (cob map_cob cob_congr cob_map cob_ofFn)
open groupHomology.inhomogeneousChains (d d_single)
variable {O G : Type} [CommRing O] [Group G] (W : Rep.{0} O G) {n : ℕ}

def tau (v : Fin (n + 1) → G) : W →ₗ[O] (Fin n → G) →₀ W := Finsupp.lsingle (fun i => (v i.castSucc)⁻¹ * v i.succ) ∘ₗ W.ρ (v 0)⁻¹

theorem tau_apply (v : Fin (n + 1) → G) (w) : tau W v w = .single (fun i => (v i.castSucc)⁻¹ * v i.succ) (W.ρ (v 0)⁻¹ w) := rfl

theorem exists_prod (v : Fin (n + 1) → G) : ∃ a g, v = fun i => a * Fin.partialProd g i := ⟨_, _, (Fin.partialProd_left_inv v).symm⟩

theorem tau_prod (a) (g : Fin n → G) (w) : tau W (fun i => a * Fin.partialProd g i) w = .single g (W.ρ a⁻¹ w) := by
  simp only [tau_apply, mul_inv_rev, mul_assoc, inv_mul_cancel_left, Fin.partialProd_right_inv, Fin.partialProd_zero, mul_one]

theorem d_tau (v : Fin (n + 2) → G) (w) : (d W n).hom (tau W v w) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • tau W (fun j => v (i.succAbove j)) w := by
  obtain ⟨a, g, rfl⟩ := exists_prod v
  rw [tau_prod, Fin.sum_univ_succ]
  refine (d_single ..).trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_))
  · simp only [Fin.zero_succAbove, Fin.partialProd_succ', ← mul_assoc, tau_prod]; simp [Fin.tail_def]
  · rw [← tau_prod, Fin.partialProd_contractNth, ← Int.cast_smul_eq_zsmul O]; simp

variable (n) in
def sig (t : List G) : W →ₗ[O] (Fin n → G) →₀ W := tau W fun i => t.getD i 1

theorem sig_ofFn (v : Fin (n + 1) → G) : sig W n (.ofFn v) = tau W v :=
  congrArg _ (funext fun i => by rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn])

omit [Group G] in
theorem exists_ofFn {t : List G} (l : t.length = n) : ∃ v : Fin n → G, .ofFn v = t := by subst l; exact ⟨_, t.ofFn_get⟩

theorem sig_map {t : List G} (l : t.length = n + 1) (a w) : sig W n (t.map (a * ·)) w = sig W n t (W.ρ a⁻¹ w) := by
  obtain ⟨v, rfl⟩ := exists_ofFn l
  rw [List.map_ofFn, sig_ofFn, sig_ofFn]; simp [tau_apply, mul_assoc]

theorem d_sig {t : List G} (l : t.length = n + 1 + 1) (w) : (d W n).hom (sig W (n + 1) t w) = cob (sig W n · w) t := by
  obtain ⟨v, rfl⟩ := exists_ofFn l
  simp only [cob_ofFn, sig_ofFn]; exact d_tau W v w

theorem exists_htpy (P : List G → Ch G) (nil : P [] = dl []) (hb : ∀ s, bd (P s) = cob P s) (eqv : ∀ a s, P (s.map (a * ·)) = mp (a * ·) (P s))
    {Q} (mem : ∀ s, P s ∈ sp Q s.length) : ∃ K : ∀ n, ((Fin n → G) →₀ W) →ₗ[O] (Fin (n + 1) → G) →₀ W, ∀ n t w, t.length = n + 1 + 1 →
      sig W (n + 1) t w - (d W _).hom (K _ (sig W _ t w)) - K n ((d W n).hom (sig W _ t w)) = ex (sig W (n + 1) · w) (P t) := by
  have len (s) := ht_mem (F := P) (K := .univ) (s := s) (fun s _ => chainSpan_mono (mem s) (by simp) rfl) (by simp)
  have he (a : G) (s : List G) : ht P (s.map (a * ·)) = mp (a * ·) (ht P s) := rc_map _ _ (by simp) (fun x s y => by rw [eqv]; simp [mp_cone]) s
  have (n : ℕ) : ∃ K : _ →ₗ[O] _, ∀ t w, t.length = n + 1 → K (sig W n t w) = ex (sig W (n + 1) · w) (ht P t) := by
    refine ⟨Finsupp.lsum ℕ fun g => ex (sig W (n + 1)) (ht P (.ofFn (Fin.partialProd g))), fun t w l => ?_⟩
    obtain ⟨v, rfl⟩ := exists_ofFn l
    obtain ⟨a, g, rfl⟩ := exists_prod v
    rw [sig_ofFn, tau_prod, Finsupp.lsum_single, List.ofFn_comp' (Fin.partialProd g) (a * ·), he, mp, map_ex]
    refine (map_ex (LinearMap.applyₗ (R := O) (M₂ := (Fin (n + 1) → G) →₀ W) (W.ρ a⁻¹ w)).toAddMonoidHom.toIntLinearMap _ _).trans (ex_congr fun t m => ?_)
    rw [extend_delta, sig_map W (by simpa using (len _ m).2)]; rfl
  choose K hK using this
  refine ⟨K, fun n t w l => ?_⟩
  have a : (d W _).hom (K _ (sig W _ t w)) = ex (sig W (n + 1) · w) (bd (ht P t)) := by
    rw [hK _ _ _ l, ex_bd]
    exact (map_ex (d W _).hom.toAddMonoidHom.toIntLinearMap _ _).trans (ex_congr fun s m => d_sig W (by rw [(len _ m).2, l]) w)
  rw [a, d_sig W l, bd_ht nil hb, map_sub, map_sub, extend_delta, map_cob, map_cob, cob_congr (s := t) fun s _ e => hK n s w (by omega)]; abel

variable [IsNoetherianRing O]

theorem finite_short (S : ShortComplex (ModuleCat.{0} O)) {M : Submodule O S.X₂} (fg : M.FG) (h : ∀ x, S.g.hom x = 0 → ∃ y, x - S.f.hom y ∈ M) :
    Module.Finite O S.homology := by
  have := Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_injective _ S.g.hom.ker.injective_subtype (fg.of_le (M.map_comap_le _)))
  have : Module.Finite O S.moduleCatLeftHomologyData.H := Module.Finite.of_surjective (S.moduleCatToCycles.range.mkQ ∘ₗ (M.comap S.g.hom.ker.subtype).subtype) (by
    rintro ⟨x⟩
    obtain ⟨y, m⟩ := h x x.2
    exact ⟨⟨x - S.moduleCatToCycles y, m⟩, ((Submodule.Quotient.eq S.moduleCatToCycles.range).2 ⟨y, (sub_sub_cancel x _).symm⟩).symm⟩)
  exact .equiv S.moduleCatHomologyIso.toLinearEquiv.symm

theorem finite_zero [Module.Finite O W] : Module.Finite O (groupHomology W 0) :=
  .of_surjective _ ((ModuleCat.epi_iff_surjective (groupHomology.H0π W)).1 inferInstance)

theorem finite_point [Module.Finite O W] (D : Dominated G Unit) : ∀ n, Module.Finite O (groupHomology W n)
  | 0 => finite_zero W
  | n + 1 => by
    obtain ⟨K, h⟩ := exists_htpy W (D.P ()) (D.nil _) (D.bd_eq _) (D.eqv · ()) (D.mem _)
    have := D.fin.to_subtype
    have key (x : (Fin (n + 1) → G) →₀ W) : x - (d W _).hom (K _ x) - K n ((d W n).hom x) ∈ ⨆ t : D.T, (sig W (n + 1) t.1.1).range := by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y a b => convert add_mem a b using 1; simp only [map_add]; abel
      | single g w =>
        rw [show Finsupp.single g w = sig W _ (.ofFn fun i => 1 * Fin.partialProd g i) w by rw [sig_ofFn, tau_prod]; simp, h _ _ _ List.length_ofFn]
        rw [← Submodule.restrictScalars_mem ℤ]
        exact ex_mem (D.mem _ _) fun t ⟨a, m⟩ l =>
          Submodule.mem_iSup_of_mem (p := fun t : D.T => (sig W (n + 1) t.1.1).range) (⟨_, m⟩ : D.T) ⟨W.ρ a w, by simp [sig_map W (l.trans List.length_ofFn)]⟩
    have := finite_short ((groupHomology.inhomogeneousChains W).sc' (n + 1 + 1) (n + 1) n)
      (Submodule.fg_iSup _ fun t : D.T => Submodule.fg_range (sig W (n + 1) t.1.1)) (by
        rw [show ((groupHomology.inhomogeneousChains W).sc' (n + 1 + 1) (n + 1) n).g = _ from groupHomology.inhomogeneousChains.d_def W n,
          show ((groupHomology.inhomogeneousChains W).sc' (n + 1 + 1) (n + 1) n).f = _ from groupHomology.inhomogeneousChains.d_def W (n + 1)]
        intro (x : (Fin (n + 1) → G) →₀ W) (z : (d W n).hom x = 0)
        have := key x
        rw [z, map_zero, sub_zero] at this
        exact ⟨_, this⟩)
    exact .equiv ((groupHomology.inhomogeneousChains W).homologyIsoSc' (n + 1 + 1) (n + 1) n (by simp) (by simp)).toLinearEquiv.symm

theorem dom_stab {H 𝒜 : Type} [Group H] [MulAction G 𝒜] (D : Dominated G 𝒜) (a : 𝒜) (j : H →* G) (inj : Function.Injective j)
    (st : ∀ γ, γ • a = a ↔ ∃ h, j h = γ) : Nonempty (Dominated H Unit) := by
  obtain ⟨c, hc⟩ : ∃ c : 𝒜 → G, ∀ γ : G, c (γ • a) • a = γ • a := ⟨Function.invFun (· • a), fun γ => Function.apply_invFun_apply (f := (· • a))⟩
  choose r hr using fun γ => (st (γ * c (γ⁻¹ • a))).1 (by rw [mul_smul, hc, smul_inv_smul])
  have fix (h) : j h • a = a := (st _).2 ⟨h, rfl⟩
  have e (h γ) : r (j h * γ) = h * r γ := inj (by rw [map_mul, hr, hr, mul_inv_rev, mul_smul, ← map_inv, fix, mul_assoc])
  refine ⟨fun _ s => mp r (D.P a (s.map j)), _, D.fin.image fun q => (q.1.map fun x => r ((c q.2)⁻¹ * x), ()), by simp [D.nil],
    fun _ s => by rw [bd_mp, D.bd_eq, cob_map, map_cob], fun h _ s => ?_, fun _ s => ex_mem (D.mem _ _) fun t ⟨γ, m⟩ l => delta_mem_span ?_ (by simpa using l)⟩
  · simpa [fix, mp_mp, e, Function.comp_def] using congrArg (mp r) (D.eqv (j h) a (s.map j))
  · exact ⟨(r γ⁻¹)⁻¹, _, m, by simp [← e, hr, mul_assoc]⟩

theorem finite_ind (H : Subgroup G) [H.FiniteIndex] (V : Rep.{0} O H) [Module.Finite O V] : Module.Finite O (Rep.ind H.subtype V) := by
  have : Module.Finite O (Rep.coind H.subtype V) := Module.Finite.of_injective
    (LinearMap.funLeft O V (fun q : G ⧸ H => q.out⁻¹) ∘ₗ (Representation.coindV H.subtype V.ρ).subtype) fun x y e => Subtype.ext <| funext fun g => by
      obtain ⟨h, k⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
      rw [show g = H.subtype h * (QuotientGroup.mk (s := H) g⁻¹).out⁻¹ by simp [k], x.2, y.2]
      exact congrArg _ (congrFun e _)
  exact .of_injective (Rep.indCoindIso V).hom.hom.toLinearMap ((Rep.mono_iff_injective _).1 inferInstance)

theorem finite_index (H : Subgroup G) [H.FiniteIndex] (D : Dominated H Unit) [fin : Module.Finite O W] (n) : Module.Finite O (groupHomology W n) := by
  induction n generalizing W with
  | zero => exact finite_zero W
  | succ n ih =>
    obtain ⟨V, f, _, _, fV⟩ : ∃ (V : Rep.{0} O G) (f : V ⟶ W), Epi f ∧ Module.Finite O V ∧ Module.Finite O (groupHomology V (n + 1)) := by
      have := finite_point (Rep.res H.subtype W) D (n + 1)
      let e := Rep.indResHomEquiv H.subtype (Rep.res H.subtype W) W
      exact ⟨_, e.symm (𝟙 _), (Rep.epi_iff_surjective _).2 fun w => ⟨Representation.IndV.mk _ _ 1 w, congrArg (·.hom w) (e.apply_symm_apply (𝟙 _))⟩,
        finite_ind H _, .equiv (groupHomology.indIso H _ _).toLinearEquiv.symm⟩
    have s : (ShortComplex.mk _ f (Limits.kernel.condition f)).ShortExact := ⟨ShortComplex.exact_kernel f⟩
    have := @ih (Limits.kernel f) (.of_injective (Limits.kernel.ι f).hom.toLinearMap ((Rep.mono_iff_injective _).1 inferInstance))
    have k {S : ShortComplex (ModuleCat.{0} O)} (e : S.Exact) (_ : Module.Finite O S.X₁) (_ : Module.Finite O S.X₃) : Module.Finite O S.X₂ :=
      ⟨(isNoetherian_of_range_eq_ker _ _ e.moduleCat_range_eq_ker).1 _⟩
    exact k (groupHomology.mapShortComplex₃_exact s (j := n) rfl) fV this

open Cx Cx.Lc NumberField
open _root_.ArtinAllFields.Ch (GeneralLinearOver)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {U : Subgroup (GA K N)} (o : IsOpen (U : Set (GA K N)))
include o

theorem exists_dom : ∃ V ≤ U, IsOpen (V : Set (GA K N)) ∧
    letI : MulAction (GeneralLinearOver K N) (GA K N ⧸ V) := .compHom _ rat; Nonempty (Dominated (GeneralLinearOver K N) (GA K N ⧸ V)) := by
  have ne : (wild 3 K).Nonempty := by
    obtain ⟨P, h, m⟩ := exists_max_ideal_of_mem_nonunits (a := ((3 : ℕ) : 𝓞 K)) fun u => by
      rw [← map_natCast (algebraMap ℤ (𝓞 K)), isUnit_map_iff, Int.isUnit_iff] at u; omega
    exact ⟨⟨P, h.isPrime, fun e => by simp [e] at m⟩, m⟩
  let V := U ⊓ cong 3 K N
  have o : IsOpen (V : Set (GA K N)) := o.inter isOpen_cong
  let _ : MulAction (GeneralLinearOver K N) (GA K N ⧸ V) := .compHom _ rat
  refine ⟨V, inf_le_left, o, adelic (U := V) (isCompact_cong.of_isClosed_subset (V.isClosed_of_isOpen o) fun _ => And.right) o (fun _ _ => rfl) fun γ b m f => ?_⟩
  obtain ⟨n, n0, e⟩ := f.exists_pow_eq_one
  exact Units.ext (Matrix.ext_iff_mulVec.2 fun x => by simpa using EpsilonCharacter.mulVec_eq_self_of_pow_mulVec_eq_self ne (by decide) (x := x) m.2 n0.ne' (by simp [e]))

theorem classes : ∃ F : Finset (GA K N), ∀ g, ∃ γ : GeneralLinearOver K N, ∃ f ∈ F, ∃ j ∈ U, g = rat γ * f * j := by
  obtain ⟨V, le, -, ⟨D⟩⟩ := exists_dom o
  let _ : MulAction (GeneralLinearOver K N) (GA K N ⧸ V) := .compHom _ rat
  refine ⟨D.fin.toFinset.image (·.2.out), fun a => ?_⟩
  obtain ⟨⟨γ, h⟩, -⟩ := (Finsupp.mem_supported ℤ _).1 (D.mem a []) (show [] ∈ _ by simp [D.nil, dl])
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul V (rat γ * a)
  exact ⟨γ⁻¹, _, Finset.mem_image.2 ⟨_, D.fin.mem_toFinset.2 h, e⟩, _, le (inv_mem u.2), by rw [map_inv]; group⟩

theorem homology (c : IsCompact (U : Set (GA K N))) (W : Rep.{0} O (U.comap rat)) (fin : Module.Finite O W) (n) : Module.Finite O (groupHomology W n) := by
  obtain ⟨V, le, o, ⟨D⟩⟩ := exists_dom o
  let _ : MulAction (GeneralLinearOver K N) (GA K N ⧸ V) := .compHom _ rat
  let H := (V.comap rat).subgroupOf (U.comap rat)
  have : H.FiniteIndex := ⟨Subgroup.relIndex_comap_ne_zero _ (EpsilonCharacter.relIndex_ne o c)⟩
  obtain ⟨D⟩ := dom_stab D (QuotientGroup.mk 1) ((Subgroup.subtype _).comp H.subtype) (Subtype.val_injective.comp Subtype.val_injective) fun γ => by
    refine (eq_comm.trans (QuotientGroup.eq (b := rat γ * 1))).trans ?_
    rw [inv_one, one_mul, mul_one]
    exact ⟨fun h => ⟨⟨⟨γ, le h⟩, h⟩, rfl⟩, by rintro ⟨h, rfl⟩; exact h.2⟩
  exact finite_index W H D n
end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.CongruenceSubgroupHomology
