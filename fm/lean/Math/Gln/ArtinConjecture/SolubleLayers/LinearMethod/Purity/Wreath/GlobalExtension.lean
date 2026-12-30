import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Wreath.Homomorphisms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SystemDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
noncomputable section
namespace ArtinSoluble.L.Purity₂.WreathDefect
open PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] (Z : Fields p C) {L D : Subgroup (𝔾 p)} {v : Place p}

theorem exists_dec (hv : v ∈ pPlaces p) : ∃ d : PadicAbsoluteGaloisGroup₂ p →ₜ* 𝔾 p, Function.Injective d ∧ d.toMonoidHom.range = v.D := by
  have j := (IsAlgClosed.lift : Qb →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨q, m, ind⟩ : ∃ q : QPlace, q.char = p ∧ PadicHodge.Ind j q.ideal := let ⟨I, a, b, c⟩ := (PadicHodge.trans p).ind j; ⟨⟨I, a⟩, QPlace.char_eq_of_mem hp.out b, c⟩
  have mem (x) : x ∈ q.D ↔ ∃ s, PadicHodge.res j s = x := by rw [QPlace.D_eq]; exact (SetLike.ext_iff.1 ((PadicHodge.trans p).range _ _ ind) x).symm
  obtain ⟨g, rfl⟩ : ∃ g : 𝔾 p, g • Place.ofQ p q = v := Place.char_eq_iff.1 (Eq.trans (by rw [Place.ofQ, Place.char_ofSeq, m]; rfl) (Eq.symm hv))
  have := isCompact_iff_compactSpace.1 (Place.ofQ p q).isClosed_D.isCompact
  have ct := ((((toAbsoluteGalois p).continuous.comp continuous_subtype_val).isClosedEmbedding (Place.bijOn_ofQ (p := p) q).1.injOn.injective).isInducing.continuous_iff
    (f := fun s : PadicAbsoluteGaloisGroup₂ p => ⟨_, Place.ofAbsGaloisRat_mem_D_ofQ.2 ((mem _).2 ⟨s, rfl⟩)⟩)).2 (((PadicHodge.trans p).inj j).2.1.congr fun s => show _ = toAbsoluteGalois p (ofAbsGaloisRat p (PadicHodge.res j s)) by simp)
  refine ⟨⟨.mk' (fun s => g * ofAbsGaloisRat p (PadicHodge.res j s) * g⁻¹) (by simp), (continuous_const.mul ct.subtype_val).mul continuous_const⟩,
    fun s t e => ((PadicHodge.trans p).inj j).1 (by simpa using congrArg (toAbsoluteGalois p) (mul_left_cancel (mul_right_cancel (b := g⁻¹) e))), Subgroup.ext fun x => ?_⟩
  rw [Place.mem_D_smul]
  refine ⟨?_, fun h => ((mem _).1 ((Place.bijOn_ofQ q).1.mapsTo h)).imp fun s e => ?_⟩
  · rintro ⟨s, rfl⟩; simpa [mul_assoc] using (Place.ofAbsGaloisRat_mem_D_ofQ (p := p)).2 ((mem _).2 ⟨s, rfl⟩)
  · change g * ofAbsGaloisRat p (PadicHodge.res j s) * g⁻¹ = x
    rw [e, Place.ofAbsGaloisRat_toGQ_of_mem_decomposition h]; group

theorem extend (o : IsOpen (L : Set (𝔾 p))) (le : L ≤ Z.K) {ι : Type} (w : ι → Place p) (hw : ∀ i, w i ∈ pPlaces p) (inj : ∀ i j, ∀ g ∈ L, g • w i = w j → i = j)
    {f : ι → 𝔾 p → ℤ_[p]} (h : ∀ i, Hom ((w i).D ⊓ L) (f i) ∧ ContinuousOn (f i) ↑((w i).D ⊓ L)) : ∃ (S : _) (F : 𝔾 p → ℤ_[p]), IsLevel Z.K S ∧ IsHom L S F ∧
      (∀ i, ∀ g ∈ (w i).D ⊓ L, F g = f i g) ∧ TrivAt L {u | u ∈ pPlaces p ∧ ∀ i, u ∉ (w i).prime L} F := by
  obtain ⟨Q, aux, -, on⟩ := Aux.exists_onto (K := ⟨L, o⟩) (𝒜 := .univ) (by have := Z.seven_le; omega) (Z.complex.mono le) (isLevel_pPlaces _)
    (.of_mul fun _ _ => ⟨1, one_mem _, trivial, trivial⟩)
  obtain ⟨φ, h1, h2, h3⟩ := on.exists_char w hw inj fun i => ⟨(h i).1.toHom, continuous_ofAdd.comp (h i).2.restrict⟩
  obtain ⟨F, hF⟩ : ∃ F : 𝔾 p → ℤ_[p], ∀ g : L, F g = (φ g).toAdd := 
    ⟨Function.extend Subtype.val (fun g : L => (φ g).toAdd) 0, fun g => Subtype.val_injective.extend_apply _ _ g⟩
  refine ⟨_, F, (isLevel_pPlaces _).union (isPrimeSet_primesOf _ aux.primeSet.2), ⟨fun a x b y => ?_,
    continuousOn_iff_continuous_restrict.2 ((continuous_toAdd.comp φ.continuous).congr fun g => (hF g).symm), fun u n g i m => (hF ⟨g, m⟩).trans
      (h3 u (fun q => n (.inr ⟨u, q, 1, one_mem _, one_smul _ _⟩)) (fun i ⟨_, _, e⟩ => n (.inl (e ▸ Place.smul_mem_pPlaces.2 (hw i)))) _ i)⟩,
    fun i g m => (hF ⟨g, m.2⟩).trans (h1 i ⟨g, m.2⟩ m.1), fun u k g d m => (hF ⟨g, m⟩).trans (h2 u k.1 k.2 _ d)⟩
  rw [hF ⟨a, x⟩, hF ⟨b, y⟩]; exact (hF (⟨a, x⟩ * ⟨b, y⟩)).trans (map_mul φ _ _)

theorem Loc.congr {ρ} {a c a' c' : 𝔾 p → ℤ_[p]} (h : Loc D ρ a c) (ea : ∀ g ∈ D, a' g = a g) (ec : ∀ g ∈ D, c' g = c g) : Loc D ρ a' c' := by
  have key {a a' : 𝔾 p → ℤ_[p]} (h : Hom D a ∧ ContinuousOn a D) (e : ∀ g ∈ D, a' g = a g) :
      ∃ k : Hom D a' ∧ ContinuousOn a' D, (k.1.map toZMod).ker = (h.1.map toZMod).ker :=
    ⟨⟨fun x u y v => by rw [e x u, e y v, e _ (mul_mem u v), h.1 x u y v], h.2.congr e⟩, Subgroup.ext fun g => and_congr_right fun m => by simp only [e g m]⟩
  obtain ⟨ha, e1⟩ := key h.ha ea
  obtain ⟨hc, e2⟩ := key h.hc ec
  exact ⟨h.hρ, ha, hc, fun s t => (h.onto s t).imp fun g k => by rwa [ea g k.1, ec g k.1], fun i g m n => (h.tower i g m n).imp fun g k => by rwa [ea g k.1],
    by rw [e1, e2]; exact h.y.imp fun g k => by rwa [ea g k.1]⟩

theorem isHom_mono {S T : Set (Place p)} {y : 𝔾 p → ℤ_[p]} (h : IsHom L S y) (le : S ⊆ T) : IsHom L T y := ⟨h.1, h.2, fun w n => h.3 w fun m => n (le m)⟩

theorem nonSplit_of {N : Subgroup (𝔾 p)} (h : ∀ l ∈ L, ∃ g ∈ v.D, l * g ∈ N) : NonSplit N L v := fun l m =>
  let ⟨g, d, n⟩ := h l m; ⟨_, n, by rw [mul_smul, Place.mem_D.1 d]⟩

theorem exists_pair (hL : Z.Ok L) (hv : v ∈ pPlaces p) : ∃ (S : _) (a c : 𝔾 p → ℤ_[p]) (n : ℕ) (w : Fin n → Place p) (ρ : Fin n → Fin p × Fin p → 𝔾 p → ZMod p),
    IsLevel Z.K S ∧ IsHom L S a ∧ IsHom L S c ∧ IsReps L (pPlaces p) w ∧ (∃ j, w j = v) ∧ (∀ j, Loc ((w j).D ⊓ L) (ρ j) a c) ∧
    (∀ w ∈ pPlaces p, ∀ s t, ∃ g ∈ w.D ⊓ L, a g = s ∧ c g = t) ∧
    ∀ N : Subgroup (𝔾 p), IsOpen (N : Set (𝔾 p)) → Galois N L → (∃ m, N.relIndex L = p ^ m) → NonSplit N L v →
      (∀ j i, ∀ g ∈ (w j).D ⊓ L, ∃ x ∈ (w j).D, x ∈ N ∧ ρ j i x = ρ j i g) → Z.Ok N := by
  have o := Z.isOpen hL
  have le := (Z.reach hL).le
  obtain ⟨n, w, re, ex⟩ : ∃ (n : ℕ) (w : Fin n → Place p), IsReps L (pPlaces p) w ∧ ∃ j, w j = v := by
    obtain ⟨n, w, re⟩ := IsPrimeSet.exists_reps (K := ⟨L, o⟩) (isLevel_pPlaces _).1
    obtain ⟨j, g, hg, e⟩ := re.surj v hv
    exact ⟨n, fun i => g • w i, ⟨fun i => Place.smul_mem_pPlaces.2 (re.1 i), fun u m => (re.2 u m).imp fun i ⟨l, hl, e⟩ => ⟨l * g⁻¹, mul_mem hl (inv_mem hg), by simpa [mul_smul]⟩,
      fun i j l hl e => re.3 i j (g⁻¹ * l * g) (mul_mem (mul_mem (inv_mem hg) hl) hg) (by simp [mul_smul, e])⟩, j, e⟩
  obtain ⟨ρ, hρ, test⟩ := Z.admissibleExtension hL
  have this (j) : ∃ a c, Loc ((w j).D ⊓ L) (ρ (w j)) a c := by
    obtain ⟨d, inj, e⟩ := exists_dec (re.1 j)
    refine exists_loc (D := (w j).D ⊓ L) inj (fun g m => e.ge m.1) ?_ ((Z.locDeg _ (re.1 j)).trans ?_) (hρ (w j))
    · convert o.preimage d.continuous using 1
      exact Set.ext fun s => and_iff_right (e.le ⟨s, rfl⟩)
    have := L.quotient_finite_of_isOpen o
    rw [Subgroup.index_comap, e, Subgroup.inf_relIndex_left]
    exact Subgroup.relIndex_le_of_le_left le (mt Subgroup.index_eq_zero_of_relIndex_eq_zero Subgroup.index_ne_zero_of_finite)
  choose _ _ loc using this
  obtain ⟨S, a, lS, ha, ea, -⟩ := extend Z o le w re.1 re.3 fun j => (loc j).ha
  obtain ⟨T, c, lT, hc, ec, -⟩ := extend Z o le w re.1 re.3 fun j => (loc j).hc
  replace loc (j) := (loc j).congr (ea j) (ec j)
  have cD {u : Place p} {x} (g : 𝔾 p) (h : x ∈ u.D) : g * x * g⁻¹ ∈ (g • u).D := Place.mem_D_smul.2 (by simpa [mul_assoc])
  refine ⟨_, a, c, n, w, fun j => ρ (w j), lS.union lT.1, isHom_mono ha Set.subset_union_left, isHom_mono hc Set.subset_union_right, re, ex, loc, fun u m s t => ?_,
    fun N oN gal pg ns H => test N oN gal pg ⟨v, hv, ns⟩ fun u m => (re.2 u m).elim fun j k => ⟨w j, k, H j⟩⟩
  obtain ⟨j, g, hg, rfl⟩ := re.2 u m
  obtain ⟨x, m, rfl, rfl⟩ := (loc j).onto s t
  exact ⟨_, ⟨cD g m.1, L.mul_mem (mul_mem hg m.2) (inv_mem hg)⟩, Hom.conj ha.1 hg m.2, Hom.conj hc.1 hg m.2⟩

theorem wreath {a : 𝔾 p → ZMod p} (ha : Hom L a) {γ} (hγ : γ ∈ D) (γ1 : a γ = 1) (le : D ≤ L) {Y : 𝔾 p → ℤ_[p]} (hY : Hom ha.ker Y) (cY : ContinuousOn Y ha.ker)
    {E : Subgroup (𝔾 p)} (gal : Galois E D) (le' : E ≤ ha.ker) (cl : IsClosed (E : Set (𝔾 p))) (ne : ∃ x ∈ E, ∑ i, toZMod (cj γ Y x i) ≠ 0) :
    Hom ha.ker (cj γ Y) ∧ ContinuousOn (cj γ Y) ha.ker ∧ (∀ l ∈ L, ∀ g ∈ ha.ker, Y (l * g * l⁻¹) = cj γ Y g (a l)) ∧
      ∃ g, ∀ m : ZMod p → ℕ, ∃ x ∈ E, (∀ i, cj γ Y x i = m i) ∧ ∀ ρ : 𝔾 p → ZMod p, Hom D ρ → ρ x = (∑ i, (m i : ZMod p)) * ρ g := by
  have pw (i : ZMod p) := pow_mem hγ i.val
  have ap (i : ZMod p) : a (γ ^ i.val) = i := by simp [ha.pow (le hγ), γ1]
  have mem (i) := ha.galois.2 _ (le (pw i))
  have H : Hom ha.ker (cj γ Y) := fun x u y v => funext fun i => (congrArg Y conj_mul.symm).trans (hY _ (mem i x u) _ (mem i y v))
  have ct : ContinuousOn (cj γ Y) ha.ker := continuousOn_pi.2 fun i => cY.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn (mem i)
  have eq : ∀ l ∈ L, ∀ g ∈ ha.ker, Y (l * g * l⁻¹) = cj γ Y g (a l) := fun l hl g m => by
    have k := inv_mem (le (pw (a l)))
    rw [cj, ← hY.conj (l := l * (γ ^ (a l).val)⁻¹) ⟨mul_mem hl k, by rw [ha _ hl _ k, ha.inv (le (pw _)), ap, add_neg_cancel]⟩ (mem (a l) g m)]
    simp [mul_assoc]
  have sh {g} (m : g ∈ E) (j i : ZMod p) : cj γ Y (γ ^ j.val * g * (γ ^ j.val)⁻¹) i = cj γ Y g (i + j) := by
    have := eq _ (le (mul_mem (pw i) (pw j))) g (le' m)
    rw [ha _ (le (pw i)) _ (le (pw j)), ap, ap] at this
    rw [← this]; simp [cj, mul_assoc]
  obtain ⟨x, m, ne⟩ := ne
  obtain ⟨g, hg, e⟩ := (H.mono le').onto (ct.mono le') cl.isCompact (fun j => gal.2 _ (pw j) x m) (fun v h => circulant ne (by simpa only [sh m] using h)) (Pi.single 0 1)
  refine ⟨H, ct, eq, g, fun m => ?_⟩
  induction m using Pi.single_induction with
  | zero => exact ⟨1, one_mem _, by simp [H.one], fun ρ h => by simp [h.one]⟩
  | add _ _ a b =>
    obtain ⟨⟨x, u, a, a'⟩, y, v, b, b'⟩ := And.intro a b
    exact ⟨_, mul_mem u v, by simp [H _ (le' u) _ (le' v), a, b], fun ρ h => by simp [h _ (gal.1 u) _ (gal.1 v), a' ρ h, b' ρ h, Finset.sum_add_distrib, add_mul]⟩
  | single j n =>
    exact ⟨_, gal.2 _ (pw (-j)) _ (pow_mem hg n), fun i => by rw [sh (pow_mem hg n), H.pow (le' hg), e]; simp [Pi.single_apply, add_neg_eq_zero],
      fun ρ h => by rw [h.conj (pw _) (gal.1 (pow_mem hg n)), h.pow (gal.1 hg)]; simp [Pi.single_apply]⟩

end ArtinSoluble.L.Purity₂.WreathDefect
