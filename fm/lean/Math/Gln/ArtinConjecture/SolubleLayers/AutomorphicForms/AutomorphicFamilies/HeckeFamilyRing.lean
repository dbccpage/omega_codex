import Gln.ArtinConjecture.GaloisFields.Families.Patching.FamilyRing
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinSoluble.X.Fr.FamF
open Filter Ultra ArtinGaloisProofs.F8_zero IsUltrametricDist
variable {p : ℕ} [Fact p.Prime]

theorem norm_bounds_of_discreteValuationRing {W K : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [NormedField K] [IsUltrametricDist K] (ν : W →+* K)
    (u : ∀ w, IsUnit w ↔ ‖ν w‖ = 1) : (∀ w, ‖ν w‖ ≤ 1) ∧ ∃ r < 1, ∀ w, ‖ν w‖ < 1 → ‖ν w‖ ≤ r := by
  have le w : ‖ν w‖ ≤ 1 := (IsLocalRing.isUnit_or_isUnit_one_sub_self w).elim (fun h => ((u _).1 h).le) fun h => by
    have := norm_add_le_max (-ν (1 - w)) 1
    rw [norm_neg, (u _).1 h] at this; simpa using this
  obtain ⟨π, h⟩ := IsDiscreteValuationRing.exists_irreducible W
  refine ⟨le, _, (le π).lt_of_ne (mt (u _).2 h.1), fun w l => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.1 (h.maximalIdeal_eq.le (mt (u w).1 l.ne))
  rw [map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (le x)

theorem teich {t : ℂ_[p]} : ArtinGaloisProofs.F8R_O.IsTeichmuellerElement p t → t ∈ Z.WittSubring p
  | .inl h => h ▸ zero_mem _
  | .inr ⟨m, c, e⟩ => Subring.le_topologicalClosure _ (Subring.subset_closure ⟨m, (Nat.Prime.coprime_iff_not_dvd Fact.out).1 c.symm, e⟩)

theorem wittSubring_le (O : Subring (PadicAlgCl p)) : Z.WittSubring p ≤ ArtinGalois.Fam.Obr O :=
  closure_mono (Subring.closure_mono fun _ ⟨m, c, e⟩ => .inr ⟨m, ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 c).symm, e⟩)

theorem add_lt {a b c : Ultra ℂ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (e : a + b = c) : ‖c‖ < 1 := e ▸ (norm_add_le_max a b).trans_lt (max_lt ha hb)
theorem le_of {z w : Ultra ℂ_[p]} (h : ‖z - w‖ < 1) (k : ‖w‖ ≤ 1) : ‖z‖ ≤ 1 := sub_add_cancel z w ▸ (norm_add_le_max _ _).trans (max_le h.le k)

def near (le : ∀ c : Z.WittSubring p, ‖c.1‖ ≤ 1) : Subring (Ultra ℂ_[p]) where
  carrier := {z | ∃ (c : ℕ → Z.WittSubring p) (w : Ultra ℂ_[p]), HasLim (fun m => (c m).1) w ∧ ‖z - w‖ < 1}
  zero_mem' := ⟨0, 0, .zero, by simp⟩
  one_mem' := ⟨1, 1, .one, by simp⟩
  neg_mem' := fun ⟨c, w, l, h⟩ => ⟨-c, _, l.neg, by rwa [neg_sub_neg, norm_sub_rev]⟩
  add_mem' := fun ⟨c, w, l, h⟩ ⟨c', w', l', h'⟩ => ⟨c + c', _, l.add l', add_lt h h' (by ring)⟩
  mul_mem' := fun ⟨c, w, l, h⟩ ⟨c', w', l', h'⟩ =>
    have m {a b : Ultra ℂ_[p]} (h : ‖a‖ < 1) (k : ‖b‖ ≤ 1) : ‖a * b‖ < 1 := (norm_mul a b).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) k).trans_lt h)
    ⟨c * c', _, l.mul l', add_lt (m h (le_of h' (l'.norm_le (.of_forall fun _ => le _)))) (m h' (l.norm_le (.of_forall fun _ => le _))) (by ring)⟩

theorem points {A W : Type} [CommRing A] [IsLocalRing A] [CommRing W] (κ : W →+* A) (ν : W →+* Ultra ℂ_[p]) (P : (A →+* Ultra ℂ_[p]) → Prop) (le)
    (u : ∀ w, IsUnit w ↔ ‖ν w‖ = 1) (lim : ∀ (c : ℕ → Z.WittSubring p) z, HasLim (fun m => (c m).1) z → ∃ w, ν w = z) (ex : ∃ y, P y)
    (lin : ∀ y, P y → ∀ w, y (κ w) = ν w) (mem : ∀ y, P y → ∀ a, y a ∈ near le) :
    (∀ y, P y → ∀ a, ¬ IsUnit a → ‖y a‖ < 1) ∧ (∀ c : ℕ → Z.WittSubring p, ∃ b, ∀ y, P y → HasLim (fun m => (c m).1) (y b)) ∧
      ∀ a, ∃ (c : ℕ → Z.WittSubring p) (b : A), (∀ y, P y → HasLim (fun m => (c m).1) (y b)) ∧ ¬ IsUnit (a - b) := by
  have key y (h : P y) a : ∃ (c : ℕ → Z.WittSubring p) (w : W), HasLim (fun m => (c m).1) (ν w) ∧ ‖y a - ν w‖ < 1 ∧ ¬ IsUnit (a - κ w) := by
    obtain ⟨c, _, l, n⟩ := mem y h a
    obtain ⟨w, rfl⟩ := lim c _ l
    refine ⟨c, w, l, n, fun u => ?_⟩
    obtain ⟨b, e⟩ := u.exists_right_inv
    obtain ⟨_, _, l', n'⟩ := mem y h b
    refine ((mul_le_of_le_one_right (norm_nonneg _) (le_of n' (l'.norm_le (.of_forall fun _ => le _)))).trans_lt n).ne ?_
    simpa [lin y h] using congrArg (‖y ·‖) e
  refine ⟨fun y h a m => ?_, fun c => ?_, fun a => ?_⟩
  · obtain ⟨c, w, l, n, k⟩ := key y h a
    refine add_lt n ((l.norm_le (.of_forall fun _ => le _)).lt_of_ne fun e => ?_) (sub_add_cancel ..)
    exact (IsLocalRing.maximalIdeal A).sub_mem m k ((sub_sub_cancel a _).symm ▸ ((u w).2 e).map κ)
  · obtain ⟨_, l⟩ := exists_hasLim (.of_forall fun m => le (c m))
    obtain ⟨w, rfl⟩ := lim c _ l
    exact ⟨κ w, fun y h => (lin y h w).symm ▸ l⟩
  · obtain ⟨c, w, l, -, k⟩ := key _ ex.choose_spec a
    exact ⟨c, κ w, fun y h => (lin y h w).symm ▸ l, k⟩

section
variable {W G K : Type} [CommRing W] [PComplete p W] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [Field K] {d : ℕ}
  (e : G ≃ₜ* Multiplicative (Fin d → ℤ_[p]))
include e

theorem range_le (R : Subring K) (F : Iwasawa W G →+* K) (c : ∀ w, F (algebraMap W _ w) ∈ R) (g : ∀ g, F (Iwasawa.of W g) ∈ R) {M : ℕ} (pos : 0 < M)
    (h : ∀ g, F (Iwasawa.of W g) ^ M = 1) (s) : F s ∈ R := by
  let θ : G →* Rˣ := ((F.toMonoidHom.comp (Iwasawa.of W)).codRestrict R g).toHomUnits
  have o := isOpen_ker_of_pow e pos θ (by ext g; exact h g)
  obtain ⟨F', a, b⟩ := exists_evalHom ((F.comp (algebraMap W _)).codRestrict R c) θ o
  have : R.subtype.comp F' = F := ringHom_ext_open (p := p) ⟨_, o⟩ (fun g (m : θ g = 1) => by simp [b, m])
    (fun w => congrArg Subtype.val (a w)) fun g => congrArg Subtype.val (b g)
  exact DFunLike.congr_fun this s ▸ (F' s).2

theorem countable_chars [CharZero K] (q : W →+* K) : {θ : G →* Kˣ | IsOfFinOrder θ}.Countable := by
  refine Set.MapsTo.countable_of_injOn (t := {f : Fin d → K | ∀ i, f i ∈ {z | IsAlgebraic ℚ z}}) (f := fun (θ : G →* Kˣ) i => (θ (e.symm (.ofAdd (Pi.single i 1)))).1) (fun θ h i => ?_) (fun θ h θ' h' k => ?_)
    (Set.countable_pi fun _ => Algebraic.countable ℚ K)
  · obtain ⟨M, pos, h⟩ := IsOfFinOrder.exists_pow_eq_one h
    refine (IsIntegral.of_pow pos ?_).isAlgebraic
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, h]; exact isIntegral_one
  obtain ⟨M, pos, h⟩ := (IsOfFinOrder.mul h (IsOfFinOrder.inv h')).exists_pow_eq_one
  obtain ⟨F, -, b⟩ := exists_evalHom q _ (isOpen_ker_of_pow e pos _ h)
  ext g
  have := (Ideal.span_le (I := RingHom.ker F)).2 (Set.range_subset_iff.2 fun i => ?_) (sub_algebraMap_aug_mem e (Iwasawa.of W g))
  · simpa [b, sub_eq_zero, mul_inv_eq_one₀] using this
  · simpa [b, sub_eq_zero, mul_inv_eq_one₀] using congrFun k i

theorem complete [IsLocalRing W] [IsNoetherianRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] {A : Type} [CommRing A] [IsLocalRing A]
    (s : Iwasawa W G →+* A) (h : s.Finite) : IsAdicComplete (IsLocalRing.maximalIdeal A) A := by
  have : CA.IsCNL W := {}
  have : CA.IsCNL (MvPowerSeries (Fin d) W) := {}
  have := CA.isCNL_of_finite_of_isLocalRing _ (h.comp (Iwasawa.coords W e).toRingEquiv.symm.finite)
  infer_instance
end

theorem fibre {S T K : Type} [CommRing S] [CommRing T] [Field K] [Algebra S T] [Module.Finite S T] (f : S →+* K) :
    {x : T →+* K | x.comp (algebraMap S T) = f}.Finite := by
  let := f.toAlgebra
  refine (Set.finite_range fun y : TensorProduct S K T →ₐ[K] K => y.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom).subset fun x h => ?_
  exact ⟨Algebra.TensorProduct.lift (.id K K) ⟨x, DFunLike.congr_fun h⟩ fun _ _ => .all .., by ext; simp⟩

theorem tensor_mem {S T W K : Type} [CommRing S] [CommRing T] [CommRing W] [CommRing K] [Algebra S T] [Algebra S W] (R : Subring K)
    (y : TensorProduct S T W →+* K) (h : ∀ x, y (Algebra.TensorProduct.includeLeftRingHom x) ∈ R) (h' : ∀ x, y.comp Algebra.TensorProduct.includeRight.toRingHom x ∈ R) (u) : y u ∈ R := by
  induction u with
  | zero => simp
  | tmul a b => simpa [← map_mul] using mul_mem (h a) (h' b)
  | add a b h k => simpa using add_mem h k

theorem count {α β γ : Type} (Cl : α → β → Prop) (Ext : β → γ → Prop) {S : Set α} (c : S.Countable) (m : ∀ a b, Cl a b → a ∈ S)
    (f : ∀ a, {b | Cl a b}.Finite) (u : ∀ a b, Cl a b → ∃! y, Ext b y) : {y | ∃ a b, Cl a b ∧ Ext b y}.Countable :=
  (c.biUnion fun a _ => (f a).countable.biUnion (t := fun b _ => {y | Ext b y}) fun b h => Set.Subsingleton.countable fun _ x _ y => (u a b h).unique x y).mono
    fun _ ⟨a, b, h, k⟩ => Set.mem_biUnion (m a b h) (Set.mem_biUnion (x := b) h k)

open ArtinGalois.Fam
variable {J : Base} {D : Datum J} {c : Coef J} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ)

theorem pComplete_coefficientRings (hO : CoefficientRingProperties) (c : Coef J) : PComplete J.p c.O ∧ PComplete J.p c.WW := by
  obtain ⟨⟨_, _, _, -, uO, -, _, _, _, mW, -⟩, -⟩ := hO J c
  have hp : (J.p : c.O) ∈ IsLocalRing.maximalIdeal c.O := fun u => (norm_p_lt c).ne ((uO _).1 u)
  refine ⟨.of_mem _ hp, .of_mem (IsLocalRing.maximalIdeal c.WW) ?_⟩
  rw [← mW, show (J.p : c.WW) = oW c (J.p : c.O) from (map_natCast _ _).symm]
  exact Ideal.mem_map_of_mem _ hp

theorem units (hO : CoefficientRingProperties) (c : Coef J) : ∀ w : c.WW, IsUnit w ↔ ‖Subring.subtype _ w‖ = 1 := by
  obtain ⟨⟨_, _, _, -, -, -, _, _, -, -, -, u⟩, -⟩ := hO J c
  simpa only [Subring.subtype_apply] using u

theorem exists_le_near₂ (hO : CoefficientRingProperties) (c : Coef J) : ∃ le, WW (Oof J c.Ep) ≤ near le := by
  obtain ⟨⟨_, _, _, -, -, ⟨_, _, -, -, uB⟩, -⟩, -⟩ := hO J c
  have := norm_bounds_of_discreteValuationRing (W := c.Br) (Subring.subtype _) (by simpa only [Subring.subtype_apply] using uB)
  simp only [Subring.subtype_apply, Subtype.forall] at this
  obtain ⟨le, r, r1, gap⟩ := this
  refine ⟨fun z => le z (wittSubring_le _ z.2), fun w ⟨a, m, l⟩ => ?_⟩
  choose t ht n using fun i => ArtinGaloisProofs.F8R_O.ball_teich (le _ (m i))
  obtain ⟨z, l'⟩ := exists_hasLim (a := t) (.of_forall fun i => le _ (wittSubring_le _ (teich (ht i))))
  exact ⟨fun i => ⟨_, teich (ht i)⟩, z, l', ((l.sub l').norm_le (.of_forall fun i => gap _ (sub_mem (m i) (wittSubring_le _ (teich (ht i)))) (n i))).trans_lt r1⟩

theorem const_mem (le) {x : PadicAlgCl J.p} (h : ‖x‖ ≤ 1) : cstQ J.p x ∈ near le := by
  obtain ⟨t, m, n⟩ := ArtinGaloisProofs.F8R_O.ball_teich ((ArtinGaloisProofs.F8R_O.norm_aC x).trans_le h)
  rw [← Ultra.norm_const, map_sub] at n
  exact ⟨fun _ => ⟨t, teich m⟩, _, hasLim_const_iff.2 tendsto_const_nhds, n⟩

theorem facts (I : ArtinGalois.ZZ.FIn) : Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT ∧ (∃ χ x, 𝓕.Cl χ x) ∧ ∀ χ x a, 𝓕.Cl χ x → ‖x a‖ ≤ 1 := by
  obtain ⟨H, C, rfl, h0, -⟩ := I.1.spec J D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, fin, -, _, -, pt, int, -⟩ := (I.2.2.2.2.1 J D c H C 𝓕.can h0).2 φ 𝓕
  obtain ⟨χ, x, _, h, -⟩ := pt 1 one_ne_zero
  exact ⟨fin, ⟨χ, x, h.1⟩, fun χ x a h => (int χ x a h).1⟩

theorem finite_cl (I : ArtinGalois.ZZ.FIn) (χ) : {x | 𝓕.Cl χ x}.Finite := by
  have := (facts 𝓕 I).1
  obtain ⟨f, -, u⟩ := ((I.2.2.2.1 J D c).2.2.1 χ).1
  exact (fibre (T := 𝓕.TT) f).subset fun x h => u _ h.2.2

theorem ext (I : ArtinGalois.ZZ.FIn) {χ x} : 𝓕.Cl χ x → ∃! y, 𝓕.Ext x y := (I.2.2.2.2.2.1 J D c 𝔊 φ 𝓕).2.2.2.2.1 χ x

section
variable {d : ℕ} (e : WeightGroup D × Dg D ≃ₜ* Multiplicative (Fin d → ℤ_[J.p])) (I : ArtinGalois.ZZ.FIn)
include e I

theorem countable : {y | 𝓕.ClW y}.Countable := by
  have := zpFinite e; have := (pComplete_coefficientRings I.2.2.1 c).1; have := (facts 𝓕 I).1
  have inj := (I.2.2.2.1 J D c).2.2.2.2.1
  have : {χ : Arith D | IsOfFinOrder χ.μ}.Countable := Set.MapsTo.countable_of_injOn (f := theta (D := D)) (t := {θ | IsOfFinOrder θ}) (fun χ h => by rw [Set.mem_setOf_eq] at h ⊢; exact theta_fin (χ := χ) h)
    (fun χ _ χ' _ k => inj _ _ (MonoidHom.ext fun g => by simpa [theta] using DFunLike.congr_fun k (g, 1))
      (MonoidHom.ext fun g => by simpa [theta] using DFunLike.congr_fun k (1, g))) (countable_chars (W := c.O) e (Subring.subtype _))
  exact count 𝓕.Cl 𝓕.Ext this (fun _ _ h => h.2.1) (finite_cl 𝓕 I) fun _ _ => ext 𝓕 I

theorem values (le) (y) : 𝓕.ClW y → ∀ a, y a ∈ near le := by
  have := zpFinite e; have := (pComplete_coefficientRings I.2.2.1 c).2
  rintro ⟨χ, x, h, k⟩
  have t a := const_mem le ((facts 𝓕 I).2.2 χ x a h)
  have of g : y.comp 𝓕.sW (Iwasawa.of c.WW g) = _ := (congrArg y (ultrapowerStructureMap_of 𝓕 g)).trans (k.1 _)
  obtain ⟨M, pos, o⟩ := (theta_fin h.2.1).exists_pow_eq_one
  have := range_le (W := c.WW) (K := PadicComplexUltrapower J.p) e (near le) (y.comp 𝓕.sW) (fun w => Set.mem_of_eq_of_mem (k.2 w) ((exists_le_near₂ I.2.2.1 c).snd w.2))
    (fun g => Set.mem_of_eq_of_mem (of g) (t _)) pos fun g => (congrArg (· ^ M) (of g)).trans ?_
  · exact tensor_mem (S := WeightDiamondIwasawaAlgebra D c) (T := 𝓕.TT) (W := SrW D c) (K := PadicComplexUltrapower J.p) (near le) y (fun a => Set.mem_of_eq_of_mem (k.1 a) (t a)) this
  rw [show x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (Iwasawa.of c.O g)) = theta χ g from h.2.2.2.1 g, ← map_pow,
    ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, o]
  exact map_one _

theorem complete' [IsLocalRing 𝓕.HeckeRingScalarExtension] : IsAdicComplete (IsLocalRing.maximalIdeal 𝓕.HeckeRingScalarExtension) 𝓕.HeckeRingScalarExtension := by
  have := zpFinite e; have := (pComplete_coefficientRings I.2.2.1 c).2; have := (facts 𝓕 I).1
  obtain ⟨⟨_, _, _, -, -, -, _, _, _, -⟩, -⟩ := I.2.2.1 J c
  exact complete (W := c.WW) (A := 𝓕.HeckeRingScalarExtension) e 𝓕.sW (finite_sW_of_module_finite 𝓕)
end

theorem lims (a : ℕ → Z.WittSubring J.p) (z) (l : HasLim (fun m => (a m).1) z) : ∃ w : c.WW, Subring.subtype _ w = z :=
  ⟨⟨z, _, fun m => wittSubring_le _ (a m).2, l⟩, rfl⟩
theorem exists_pt (I : ArtinGalois.ZZ.FIn) : ∃ y, 𝓕.ClW y := let ⟨χ, x, h⟩ := (facts 𝓕 I).2.1; (ext 𝓕 I h).exists.imp fun _ k => ⟨χ, x, h, k⟩
theorem lin (y) : 𝓕.ClW y → ∀ w, y (𝓕.sW.comp (algebraMap c.WW _) w) = Subring.subtype _ w := fun ⟨_, _, _, k⟩ w => by
  rw [RingHom.comp_apply, Subring.subtype_apply]; exact k.2 w

theorem _root_.ArtinSoluble.X.Fr.heckeFamilyRing_classicalPoints : ArtinGalois.FamilyRingLevelEuler.FamilyHeckeRingLocalNoetherian := fun I J _ D c 𝔊 φ 𝓕 _ _ _ =>
  have f := (I.2.2.2.2.2.1 J D c 𝔊 φ 𝓕).2.2
  have loc := f.1
  have e := (exists_torusEquiv (r := D.r) (I.2.2.2.1 J D c).1.choose_spec.some).some
  ⟨loc, f.2.1, complete' 𝓕 e I, countable 𝓕 e I, f.2.2.2, points (A := 𝓕.HeckeRingScalarExtension) (W := c.WW) (𝓕.sW.comp (algebraMap c.WW _)) (Subring.subtype _) 𝓕.ClW
    (exists_le_near₂ I.2.2.1 c).fst (units I.2.2.1 c) lims (exists_pt 𝓕 I) (lin 𝓕) (values 𝓕 e I _)⟩

end ArtinSoluble.X.Fr.FamF
