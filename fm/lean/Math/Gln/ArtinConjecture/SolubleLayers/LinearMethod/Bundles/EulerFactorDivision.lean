import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.AnticyclotomicTori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Specialisation
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.LocalRanks
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ : Type} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
  [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [IsIntegrallyClosed Λ] [CharZero Λ]

namespace Desc
open Iwasawa IsLocalRing
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem map_ne {P : Polynomial Λ} (h : P.coeff 0 = 1) : P.map (residue Λ) ≠ 0 := fun e => by simpa [h] using congrArg (·.coeff 0) e

theorem regular (E : Edge p G) {e y : Iwasawa Λ G} (q : G →ₜ* G ⧸ E.D) (hq : ∀ g, q g = 1 ↔ g ∈ E.D) (h : IsPrimitive (push Λ q e)) (J : Ideal (Iwasawa Λ E.D)) :
    e * y ∈ J.map (push Λ E.incl).toRingHom → y ∈ J.map (push Λ E.incl).toRingHom := by
  have := E.zpFinite
  have := charP_residueField Λ (Fact.out : p.Prime)
  have k : ∀ y, y ∈ (maximalIdeal (Iwasawa Λ E.D)).map (push Λ E.incl).toRingHom ↔ mapCoeff _ (residue Λ) (push Λ q y) = 0 := fun y => by
    refine ⟨fun h => (Ideal.map_le_iff_le_comap (K := RingHom.ker ((mapCoeff _ (residue Λ)).comp (push Λ q).toRingHom))).mpr (fun x hx => ?_) h, fun h => ?_⟩
    · have : RingHom.ker (aug Λ E.D) ≤ RingHom.ker ((push Λ q).comp (push Λ E.incl)) := by
        rw [ker_aug (p := p)]; exact augIdeal_le.mpr fun g _ => by simp [(hq g).mpr g.2]
      have e : push Λ q (push Λ E.incl x) = algebraMap Λ _ (aug Λ _ x) := by simpa [sub_eq_zero] using @this (x - algebraMap Λ _ (aug Λ _ x)) (by simp)
      have z : residue Λ (aug Λ _ x) = 0 := (residue_eq_zero_iff _).mpr fun u => hx ((Iwasawa.isUnit_iff (p := p) x).mpr u)
      exact (congrArg (mapCoeff _ (residue Λ)) e).trans (by simp [z])
    rw [← push_mapCoeff, ← RingHom.mem_ker, ker_push (p := p)] at h
    replace h : y ∈ (((maximalIdeal (Iwasawa Λ E.D)).map (push Λ E.incl).toRingHom).map (mapCoeff G (residue Λ))).comap (mapCoeff G (residue Λ)) :=
      Ideal.mem_comap.mpr <| augIdeal_le.mpr (fun g hg => by
        simpa using Ideal.mem_map_of_mem (mapCoeff G (residue Λ)) (Ideal.mem_map_of_mem (push Λ E.incl).toRingHom
          (show of Λ (⟨g, (hq g).mp hg⟩ : E.D) - 1 ∈ maximalIdeal _ by simp [Iwasawa.isUnit_iff]))) h
    rw [Ideal.comap_map_of_surjective' _ (mapCoeff_surjective (p := p) residue_surjective), ker_mapCoeff (p := p) _ (IsNoetherian.noetherian _), ker_residue] at h
    refine sup_le (α := Ideal (Iwasawa Λ G)) le_rfl (Ideal.map_le_iff_le_comap.mpr fun a ha => ?_) h
    simpa using Ideal.mem_map_of_mem (push Λ E.incl).toRingHom (map_nonunit (algebraMap Λ _) a ha)
  let _ := (push Λ E.incl).toRingHom.toAlgebra
  obtain ⟨B⟩ := E.nonempty_tameBasis
  have := Bdry.flat_of_pi ((B.e Λ).toLinearEquiv (R := Iwasawa Λ E.D) fun a x => funext (B.e_mul Λ a x))
  refine FlatRegular.of_le_jacobson (A := Iwasawa Λ E.D) (x := e) (fun y hy => (k y).mpr (h.residue_mem_nonZeroDivisors.1 _ ?_))
    ((le_maximalIdeal fun e => ?_).trans (maximalIdeal_le_jacobson _))
  · simpa only [map_mul] using (k _).mp hy
  · simpa using (k 1).mp ((Ideal.eq_top_iff_one _).mp e)

variable (Λ) in
def measureDivisors (E : Edge p G) : Submonoid (Iwasawa Λ G) where
  carrier := {e | ∀ x : E.𝔸 Λ, algebraMap _ _ e * x ∈ Set.range (algebraMap (Iwasawa Λ G) _) → x ∈ Set.range (algebraMap (Iwasawa Λ G) _)}
  one_mem' x h := by rwa [map_one, one_mul] at h
  mul_mem' a b x h := b _ (a _ (by rwa [map_mul, mul_assoc] at h))

theorem cancel (E : Edge p G) {e a : Iwasawa Λ G} (he : e ∈ nonZeroDivisors _) {x : E.𝔸 Λ} (h : algebraMap _ _ a = algebraMap _ _ e * x) (d : e ∣ a) :
    x ∈ Set.range (algebraMap (Iwasawa Λ G) _) :=
  d.imp fun c k => Module.Flat.isSMulRegular_of_nonZeroDivisors (M := E.𝔸 Λ) he (by simpa only [Algebra.smul_def, k, map_mul] using h)

theorem aeval_mem (E : Edge p G) (l : G →ₜ* Multiplicative ℚ_[p]) (le : E.D ≤ l.ker) {g} (hg : l g ≠ 1) {P : Polynomial Λ} (hP : P.coeff 0 = 1) :
    P.aeval (of Λ g) ∈ measureDivisors Λ E := fun x ⟨a, h⟩ => by
  let q : G →ₜ* G ⧸ E.D := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  have pr : IsPrimitive (push Λ q (P.aeval (of Λ g))) := by
    rw [← Polynomial.aeval_algHom_apply, push_of]
    exact isPrimitive_aeval (p := p) (fun f => not_isOfFinOrder_of_isMulTorsionFree hg ((QuotientGroup.lift _ _ le).isOfFinOrder f)) (map_ne hP)
  generalize P.aeval (of Λ g) = e at h pr
  refine cancel E (IsPrimitive.of_push q pr).mem_nonZeroDivisors h ((Ideal.Quotient.eq_zero_iff_dvd _ _).mp ?_)
  refine (Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := _ ⧸ Ideal.span {e}) _ (E.isPrimary_I Λ).ne_top).le (Submodule.mem_iInf _ |>.mpr fun k => ?_)
  obtain ⟨c, j, hc⟩ := x.approx k
  have m : E.T Λ ^ j * a - e * c ∈ E.I Λ ^ k := (Bdry.term_mem_iff (T := E.T Λ) (j := j)).mp (by
    convert Ideal.mul_mem_left _ (algebraMap _ _ e) hc using 1
    simp only [map_sub, map_mul, map_pow]
    linear_combination h + algebraMap _ (E.𝔸 Λ) a * Bdry.pow_mul_inv_pow (I := E.I Λ) (T := E.T Λ) j)
  have := regular (y := c) E q QuotientGroup.eq_one_iff pr (.span {E.units.T Λ ^ j} ⊔ E.units.I Λ ^ k)
  rw [Ideal.map_sup, Ideal.map_pow, ← E.I_eq_map_units Λ, Ideal.map_span, Set.image_singleton, map_pow,
    show (push Λ E.incl).toRingHom (E.units.T Λ) = _ from E.push_T Λ, Ideal.mem_span_singleton_sup, Ideal.mem_span_singleton_sup] at this
  obtain ⟨d, r, hr, rfl⟩ := this ⟨a, _, neg_mem m, by ring⟩
  have : a - e * d ∈ E.I Λ ^ k := by
    rw [← Bdry.algebraMap_mem_iff (T := E.T Λ), ← Ideal.unit_mul_mem_iff_mem _ ((Bdry.isUnit_T _ _).pow j), ← map_pow, ← map_mul, Bdry.algebraMap_mem_iff]
    convert add_mem m (Ideal.mul_mem_left _ e hr) using 1; ring
  convert Submodule.smul_mem_smul this (Submodule.mem_top (x := (1 : _ ⧸ Ideal.span {e}))) using 1
  simp [Algebra.smul_def]

theorem exists_dir {g : G} (h : ¬ IsOfFinOrder g) : ∃ l : G →ₜ* Multiplicative ℚ_[p], l g ≠ 1 := by
  obtain ⟨n, q, -, -, tor⟩ := IsFiniteZpModule.exists_torus (p := p) G
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (mt (tor g).mpr h)
  exact ⟨(Aux.mulHom (PadicInt.Coe.ringHom.toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i)) (continuous_apply i).subtype_val).comp q,
    fun e => hi (PadicInt.ext e)⟩

include p in
theorem exists_nhds {a b : G} (h : IndepPair a b) : ∃ U V : Set G, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧
    ∀ x y, x ∈ U ∨ x⁻¹ ∈ U → y ∈ V ∨ y⁻¹ ∈ V → IndepPair x y := by
  obtain ⟨l, hl⟩ := exists_dir h.1
  obtain ⟨m, ma, mb⟩ : ∃ m : G →ₜ* Multiplicative ℚ_[p], m a = 1 ∧ m b ≠ 1 := by
    have := (Subgroup.closure {a}).isClosed_topologicalClosure
    obtain ⟨m, hm⟩ := exists_dir (p := p) (g := (b : G ⧸ (Subgroup.closure {a}).topologicalClosure)) fun f =>
      let ⟨n, pos, e⟩ := f.exists_pow_eq_one; h.2 n pos ((QuotientGroup.eq_one_iff (b ^ n)).mp e)
    exact ⟨m.comp ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩,
      (congrArg m ((QuotientGroup.eq_one_iff a).mpr (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl)))).trans (map_one m), hm⟩
  obtain ⟨U, V, oU, oV, hU, hV, sub⟩ := isOpen_prod_iff.mp (isOpen_ne_fun (f := fun x : G × G => (l x.1).toAdd * (m x.2).toAdd)
    (g := fun x => (m x.1).toAdd * (l x.2).toAdd) (by fun_prop) (by fun_prop)) a b (by simp [hl, ma, mb])
  refine ⟨U, V, oU, oV, hU, hV, fun x y hx hy => ?_⟩
  have ne : (l x).toAdd * (m y).toAdd ≠ (m x).toAdd * (l y).toAdd := by
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simpa using sub (Set.mk_mem_prod hx hy)
  refine .of_hom (fun f => ne ?_) (H := Multiplicative ℚ_[p])
    ⟨.mk' (fun y => .ofAdd ((l x).toAdd * (m y).toAdd - (m x).toAdd * (l y).toAdd)) fun _ _ => by rw [← ofAdd_add]; congr 1; simp; ring,
      show Continuous fun y => (l x).toAdd * (m y).toAdd - (m x).toAdd * (l y).toAdd by fun_prop⟩
    (sub_eq_zero.mpr (mul_comm (l x).toAdd _)) (not_isOfFinOrder_of_isMulTorsionFree (sub_ne_zero.mpr ne))
  simp [show ∀ l : G →ₜ* Multiplicative ℚ_[p], l x = 1 from fun l => (l.toMonoidHom.isOfFinOrder f).eq_one']

def Sees (A : Lev D) (φ : D.GK) : Prop := ∃ l : D.T A.S →ₜ* Multiplicative ℚ_[p], A.edge.D ≤ l.ker ∧ l (D.toT _ φ) ≠ 1

def tameFrobeniusElements (S : Lev D) : Set D.GK := {φ | ∃ w ∈ S.S \ pPlaces p, w.IsFrob D.K φ}

theorem sees_of_onto {S A : Lev D} (o : Aux.Onto D.K ℚ_[p] S.S A.S) : ∀ φ ∈ tameFrobeniusElements S, Sees A φ := fun φ ⟨w, hw, hφ⟩ => by
  have gd := (S.good w hw.1 hw.2).1
  have := D.zpFinite_T (isLevel_pPlaces _).1
  obtain ⟨m, hm⟩ := exists_dir (p := p) (not_isOfFinOrder_of_isMulTorsionFree ((D.good_iff hw.2 hφ).mp gd).2)
  obtain ⟨F, h1, h2, h3⟩ := o.exists_char (fun _ : Unit => w) (fun _ => hw.1) (by simp) fun _ =>
    (m.comp D.toΓ).comp ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩
  replace h1 : ∀ x : D.GK, ↑x ∈ w.D → F x = m (D.toΓ x) := h1 ()
  have unr : ∀ v ∉ A.S, ∀ g : D.GK, ↑g ∈ v.I → F g = 1 := fun v hv => by
    by_cases e : v ∈ w.prime D.K
    exacts [Aux.unram_of_mem_prime F e fun x hx => by rw [h1 x (w.I_le_D hx), toTor_inertia hw.2 hx, map_one], h3 v hv fun _ => e]
  have c2 : D.c * D.c ∈ D.K.toSubgroup := D.N_le_K D.c_sq
  have cc : ∀ g, D.c⁻¹ * D.cK g * D.c = g := fun g => show D.c⁻¹ * (D.c * g * D.c⁻¹) * D.c = g by group
  obtain ⟨l, hl⟩ := Lev.exists_hom_of_isAnticyclotomic (S := A.S) (h := fun g => (F g).toAdd - (F (D.cK g)).toAdd) ⟨by fun_prop, fun _ _ => by simp; ring,
    fun v hv g hg => by
      rw [unr v hv g hg, unr (D.c • v) (fun h => hv ((A.level.stable.smul_mem_iff c2).mp (mul_smul D.c D.c v ▸ A.cStable _ h))) _ (by rwa [Place.mem_I_smul, cc]), sub_self],
    fun g h e => by
      obtain rfl : h = D.cK g := Subtype.ext e
      rw [show D.cK (D.cK g) = ⟨_, c2⟩ * g * ⟨_, c2⟩⁻¹ from Subtype.ext (show D.c * (D.c * g * D.c⁻¹) * D.c⁻¹ = D.c * D.c * g * (D.c * D.c)⁻¹ by simp [mul_assoc])]
      simp⟩
  have atp := fun v (hv : v ∈ pPlaces p) => h2 v (S.level.2 hv) fun _ ⟨g, hg, e⟩ => hw.2 (((isLevel_pPlaces _).stable.smul_mem_iff hg).mp (e ▸ hv))
  refine ⟨l, iSup₂_le fun v hv => Subgroup.map_le_iff_le_comap.mpr fun g hg => (hl g).trans ?_, ?_⟩
  · rw [atp v hv g (v.I_le_D hg), atp _ (Lev.cStable_pPlaces D v hv) _ (by rw [Place.mem_D_smul, cc]; exact v.I_le_D hg), sub_self]; rfl
  · rw [hl, h1 φ hφ.mem_D, h2 _ (S.cStable w hw.1) (fun _ => gd.c_notMem_prime) _ (by rw [Place.mem_D_smul, cc]; exact hφ.mem_D)]
    simpa using hm

theorem exists_aux (S : Lev D) {O : Set (D.T S.S)} (op : IsOpen O) (P : D.GK → Prop) (hO : ∀ g, P g ↔ D.toT _ g ∈ O) (ne : ∃ g, P g) (gd : ∀ g, P g → D.toΓ g ≠ 1) :
    ∃ A : Lev D, (∀ φ ∈ tameFrobeniusElements S, Sees A φ) ∧ ∀ φ ∈ tameFrobeniusElements A, P φ ∨ P φ⁻¹ := by
  simp only [hO] at ne gd ⊢
  obtain ⟨t, ht⟩ : O.Nonempty := ⟨_, ne.choose_spec⟩
  obtain ⟨g, -, e, rfl⟩ := D.exists_toT_eq S.level.1 t
  obtain ⟨Q, aux, deep, o⟩ := Aux.exists_onto_rat (𝒜 := Subtype.val '' {g : D.GK | D.toT _ g ∈ O}) D.p_ne_two (D.E.complex.mono D.K_le_E) S.level
    (D.K.isOpen.isOpenMap_subtype_val _ (op.preimage (D.toT _).continuous)) ⟨g, ⟨g, ht, rfl⟩, g.2, e⟩
  have fr : ∀ w ∈ Q, ∀ φ : D.GK, w.IsFrob D.K φ → D.toT _ φ ∈ O := fun w hw φ hφ => by
    obtain ⟨_, ⟨g, hg, rfl⟩, -, e⟩ := aux.cl_frob hw hφ
    have := congrArg (D.classGroupToMinusQuotient _) (e _ subset_rfl)
    simp only [cl_coe, Tor.ofCl_toCl] at this
    rwa [this]
  have hP := isPrimeSet_primesOf D.Kc.toSubgroup aux.primeSet.finite
  have nm : ∀ g ∈ D.Kc, ∀ x, g * x * g⁻¹ ∈ D.K.toSubgroup ↔ x ∈ D.K.toSubgroup := fun g hg x =>
    ⟨fun e => by simpa [mul_assoc] using D.conj_mem_K (inv_mem (D.basicData_Kc_le_F hg)) e, D.conj_mem_K (D.basicData_Kc_le_F hg)⟩
  refine ⟨⟨_, (isLevel_pPlaces _).union (hP.mono D.setting_le_conjugationFixedField), fun w => Or.imp (Lev.cStable_pPlaces D w) (hP.stable _ D.conjugation_mem_conjugationFixedField w), fun v h n => ?_⟩,
    sees_of_onto (o.mono fun w hw => .inr ⟨w, hw, 1, one_mem _, one_smul _ _⟩), ?_⟩
  · obtain ⟨w, hw, g, hg, rfl⟩ := h.resolve_left n
    obtain ⟨φ, hφ⟩ := w.exists_isFrob D.K
    exact ⟨(D.good_smul (D.basicData_Kc_le_F hg)).mpr ((D.good_iff (fun h => Set.disjoint_left.mp aux.disjoint (S.level.2 h) hw) hφ).mpr ⟨hφ.mem, gd _ (fr w hw _ hφ)⟩),
      (deep w hw).conj (nm g hg)⟩
  rintro φ ⟨v, h, hφ⟩
  obtain ⟨w, hw, g, hg, rfl⟩ := h.1.resolve_left h.2
  have : g ∈ D.K ∨ D.c * g ∈ D.K := (D.mem_Kc.mp hg).imp_right fun h => by simpa [mul_assoc] using mul_mem (show D.c * D.c ∈ D.K from D.N_le_K D.c_sq) h
  refine this.imp (fun h => fr _ (aux.primeSet.stable g h w hw) φ hφ) fun h => ?_
  simpa using fr _ (aux.primeSet.stable _ h w hw) (D.cK φ) (by rw [mul_smul]; exact hφ.conj (nm _ D.conjugation_mem_conjugationFixedField))

theorem exists_pair (S : Lev D) : ∃ A A' : Lev D, (∀ φ ∈ tameFrobeniusElements (S ⊔ A'), Sees A φ) ∧ (∀ φ ∈ tameFrobeniusElements (S ⊔ A), Sees A' φ) ∧
    ∀ φ ∈ tameFrobeniusElements A, ∀ φ' ∈ tameFrobeniusElements A', IndepPair (D.toΓ φ) (D.toΓ φ') := by
  obtain e | ⟨φ₀, h₀⟩ := (tameFrobeniusElements S).eq_empty_or_nonempty
  · exact ⟨⊥, ⊥, by simp [e], by simp [e], fun _ ⟨_, h, _⟩ => (h.2 h.1).elim⟩
  have := D.zpFinite_T (isLevel_pPlaces _).1
  obtain ⟨a, b, -, -, ab⟩ := D.indepPair_of_mem_pPlaces (D.B.place_mem 1)
  obtain ⟨U, V, oU, oV, hU, hV, ind⟩ := exists_nhds (p := p) ab
  obtain ⟨A, sA, fA⟩ := exists_aux S (oU.preimage (map_continuous (D.TorusToGamma S.level.2))) (D.toΓ · ∈ U) (fun g => by rw [Set.mem_preimage, Tor.map_toTor]) ⟨a, hU⟩
    fun g h e => (ind (D.toΓ g) _ (.inl h) (.inl hV)).1 (e ▸ .one)
  obtain ⟨l, le, ne⟩ := sA φ₀ h₀
  obtain ⟨g, hg⟩ : ∃ g, D.toΓ g ∈ V ∧ l (D.toT _ g) ≠ 1 := by
    by_contra! z
    obtain ⟨n, pos, hn⟩ := Filter.frequently_atTop.mp ((mapClusterPt_one_atTop_pow φ₀).frequently
      ((oV.preimage (f := fun g => D.toΓ (b * g)) (by fun_prop)).mem_nhds (by simpa))) 1
    simpa [z b hV, ne, Nat.one_le_iff_ne_zero.mp pos] using z _ hn
  obtain ⟨A', sA', fA'⟩ := exists_aux (S ⊔ A) ((oV.preimage (map_continuous (D.TorusToGamma (S ⊔ A).level.2))).inter
    ((isOpen_ne (x := 1)).preimage (map_continuous <| l.comp (Tor.map _ _ (show A.S ⊆ (S ⊔ A).S from Set.subset_union_right))))) (fun g => D.toΓ g ∈ V ∧ l (D.toT _ g) ≠ 1)
    (fun g => by rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage, ContinuousMonoidHom.coe_comp, Function.comp_apply, Tor.map_toTor, Tor.map_toTor, Set.mem_setOf_eq]) ⟨g, hg⟩
    fun g h e => (ind _ (D.toΓ g) (.inl hU) (.inl h.1)).2 1 one_pos (subset_closure (by simp [e]))
  simp only [map_inv, inv_ne_one] at fA fA'
  refine ⟨A, A', fun φ ⟨w, h, f⟩ => h.1.elim (fun m => sA φ ⟨w, ⟨m, h.2⟩, f⟩) fun m => ⟨l, le, ?_⟩, sA',
    fun φ h φ' h' => ind _ _ (fA φ h) ((fA' φ' h').imp And.left And.left)⟩
  exact (fA' φ ⟨w, ⟨m, h.2⟩, f⟩).elim And.right And.right

theorem coprime {R : Type} [CommRing R] {s t : Set R} (nz : s ⊆ nonZeroDivisors R) (h : ∀ a ∈ s, ∀ b ∈ t, ∀ x, a ∣ b * x → a ∣ x) {a b}
    (ha : a ∈ Submonoid.closure s) (hb : b ∈ Submonoid.closure t) {x} (d : a ∣ b * x) : a ∣ x := by
  induction hb using Submonoid.closure_induction_left with
  | one => simpa using d
  | mul_left b hb b' _ ih =>
    refine ih ?_
    clear ih
    rw [mul_assoc] at d
    generalize b' * x = y at d
    induction ha using Submonoid.closure_induction_left generalizing y with
    | one => exact one_dvd _
    | mul_left a ha a' _ ih =>
      obtain ⟨y, rfl⟩ := h a ha b hb y (dvd_of_mul_right_dvd d)
      exact mul_dvd_mul_left _ (ih _ ((dvd_cancel_left_mem_nonZeroDivisors (nz ha)).mp (by rwa [mul_left_comm])))

end Desc

variable (D Λ) in
theorem frequently_descends : ∃ᶠ S : Lev D in atTop, ∀ (a : Iwasawa Λ (D.T S.S)) (b : (⊥ : Lev D).edge.𝔸 Λ),
    (∀ S' (h : S' ≤ S), ∃ x, ∃ e ∈ Lev.eulerFactorSubmonoid S' S Λ, ∃ e' ∈ Lev.eulerFactorSubmonoid ⊥ S' Λ,
      Lev.res Λ h (algebraMap _ _ a) = algebraMap _ _ e * x ∧ Lev.res Λ (bot_le : ⊥ ≤ S') x = algebraMap _ _ e' * b) →
    ∃ b' : Iwasawa Λ (D.T (⊥ : Lev D).S), algebraMap _ _ b' = b := by
  refine frequently_atTop.mpr fun S => ?_
  obtain ⟨A, A', s, s', ind⟩ := Desc.exists_pair S
  refine ⟨S ⊔ A ⊔ A', le_sup_left.trans le_sup_left, fun a b H => ?_⟩
  have key : ∀ {X Y : Lev D}, S ⊔ A ⊔ A' = Y ⊔ X → (∀ φ ∈ Desc.tameFrobeniusElements Y, Desc.Sees X φ) → ∃ e ∈ Lev.eulerFactorSubmonoid ⊥ X Λ,
      ∃ c : Iwasawa Λ (D.T (⊥ : Lev D).S), algebraMap _ _ c = algebraMap _ _ e * b := fun {X Y} eq s => by
    obtain ⟨x, e, he, e', he', h, h'⟩ := H X (eq ▸ le_sup_right)
    have le : Lev.eulerFactorSubmonoid X (Y ⊔ X) Λ ≤ Desc.measureDivisors Λ X.edge := Submonoid.closure_le.mpr <| by
      rintro _ ⟨w, hw, φ, P, hφ, hP, rfl⟩
      obtain ⟨l, le, ne⟩ := s φ ⟨w, ⟨hw.1.resolve_right hw.2, fun h => hw.2 (X.level.2 h)⟩, hφ⟩
      exact Desc.aeval_mem _ l le ne hP
    rw [Edge.map_algebraMap] at h
    obtain ⟨x, rfl⟩ := le (eq ▸ he) x ⟨_, h⟩
    rw [Edge.map_algebraMap] at h'
    exact ⟨e', he', _, h'⟩
  obtain ⟨e, he, c, hc⟩ := key (sup_right_comm _ _ _) s
  obtain ⟨e', he', c', hc'⟩ := key rfl s'
  have nz : Lev.eulerFactorSubmonoid ⊥ A Λ ≤ nonZeroDivisors _ := Submonoid.closure_le.mpr <| by
    rintro _ ⟨w, hw, φ, P, hφ, hP, rfl⟩
    exact (Iwasawa.isPrimitive_aeval (p := p) (g := D.toT (⊥ : Lev D).S φ)
      (not_isOfFinOrder_of_isMulTorsionFree ((D.good_iff hw.2 hφ).mp (A.good w hw.1 hw.2).1).2) (Desc.map_ne hP)).mem_nonZeroDivisors
  refine Desc.cancel _ (nz he) hc (Desc.coprime (Submonoid.closure_le.mp nz) ?_ he he' ⟨c', (⊥ : Lev D).edge.algebraMap_injective ?_⟩)
  · rintro _ ⟨w, hw, φ, P, hφ, hP, rfl⟩ _ ⟨w', hw', φ', P', hφ', hP', rfl⟩ x
    exact Iwasawa.IndepPair.dvd_of_dvd_mul (G := D.T (⊥ : Lev D).S) (ind φ ⟨w, hw, hφ⟩ φ' ⟨w', hw', hφ'⟩) (Desc.map_ne hP) (Desc.map_ne hP')
  · rw [map_mul, map_mul, hc, hc', mul_left_comm]

end ArtinSoluble.L.LagrangianBundles
