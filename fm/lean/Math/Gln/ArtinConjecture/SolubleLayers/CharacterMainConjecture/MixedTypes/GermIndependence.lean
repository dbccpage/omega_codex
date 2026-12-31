import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.GaloisFormSymbols
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.SenWeightChains
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defect

noncomputable section
namespace ArtinSoluble.C.Mix.GaloisFormGerms
open Iwasawa System PowerSeries Lines

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {w : Place p} {ι ι' : Type}

theorem ofChar_eq {G R : Type} [Group G] [CommRing R] (U : G →* Rˣ) (g) : MatRep.ofChar U g () () = U g := by simp

section sim
variable {f g h : Dir p (Cl K.toSubgroup T) → (𝕌 p)⟦X⟧}

theorem sim_symm : Sim t f g → Sim t g f := fun ⟨u, n, H⟩ => ⟨u⁻¹, by simp [n], fun l hl => by
  obtain ⟨q, rfl, e⟩ := H l hl
  exact ⟨q⁻¹, by simp, by rw [e, ← mul_assoc, PowerSeries.inv_mul_cancel _ (norm_ne_zero_iff.1 (ne_zero_of_eq_one n)), one_mul]⟩⟩

theorem sim_trans : Sim t f g → Sim t g h → Sim t f h := fun ⟨u, n, H⟩ ⟨u', n', H'⟩ => ⟨u * u', by simp [n, n'], fun l hl =>
  let ⟨q, e⟩ := H l hl; let ⟨q', e'⟩ := H' l hl; ⟨q * q', by simp [e, e', mul_assoc]⟩⟩

theorem sim_mul (h : Dir p (Cl K.toSubgroup T) → (𝕌 p)⟦X⟧) : Sim t f g → Sim t (fun l => h l * f l) fun l => h l * g l := fun ⟨u, n, H⟩ =>
  ⟨u, n, fun l hl => (H l hl).imp fun q e => ⟨e.1, by simp only [e.2, mul_left_comm]⟩⟩

theorem sim_prod [Fintype ι] {f g : ι → Dir p (Cl K.toSubgroup T) → (𝕌 p)⟦X⟧} (h : ∀ i, Sim t (f i) (g i)) :
    Sim t (fun l => ∏ i, f i l) fun l => ∏ i, g i l := by
  choose u n H using h
  refine ⟨∏ i, u i, by simp [n], fun l hl => ?_⟩
  choose q a b using fun i => H i l hl
  exact ⟨∏ i, q i, by simp [a, b, Finset.prod_mul_distrib]⟩

theorem comp_mem (hL : L.toSubgroup ≤ K.toSubgroup) (k : S ⊆ T) {l} (h : l ∈ V t K S) : l.comp (Cl.map hL k) ∈ V t L T :=
  fun w hw g hg => (congrArg l (map_toCl hL k g)).trans (h w hw _ hg)

theorem sim_comp (hL : K.toSubgroup ≤ L.toSubgroup) (k : S ⊆ T) :
    Sim t f g → Sim (K := L) (T := S) t (fun l => f (l.comp (Cl.map hL k))) fun l => g (l.comp (Cl.map hL k)) :=
  fun ⟨u, n, H⟩ => ⟨u, n, fun _ hl => H _ (comp_mem hL k hl)⟩
end sim

variable (t K) in
def Lists (σ : ι → 𝔾 p) : Prop := ∃ e : ι ≃ t.Off K, ∀ i, (e i).1 = ↑(σ i)

variable {σ : ι → 𝔾 p} {σ' : ι' → 𝔾 p}

theorem Lists.off (h : Lists t K σ) (ht : t.Good) (hK : t.Over K) (i) : IsOff t (σ i) :=
  let ⟨e, k⟩ := h; (isOff_out ht hK _).1 (k i ▸ (e i).2)

theorem Lists.up (h : Lists t K σ) (ht : t.Good) (hK : t.Over K) {τ : ι' → 𝔾 p} (hτ : IsCosetReps K.toSubgroup L τ)
    (n : ∀ a ∈ K, ∀ b ∈ K, a * b ∈ L → b * a ∈ L) : Lists t L fun x : ι × ι' => σ x.1 * (τ x.2)⁻¹ := by
  have o := h.off ht hK
  obtain ⟨e, he⟩ := h
  refine ⟨.ofBijective (fun x => ⟨↑(σ x.1 * (τ x.2)⁻¹), (isOff_out ht (fun g k => hK g (hτ.le k)) _).2
    ((isOff_mul ht hK _ (inv_mem (hτ.mem _))).2 (o _))⟩) ⟨fun ⟨i, a⟩ ⟨j, b⟩ h => ?_, fun s => ?_⟩, fun _ => rfl⟩
  · have h : (σ i * (τ a)⁻¹)⁻¹ * (σ j * (τ b)⁻¹) ∈ L := QuotientGroup.eq.1 (congrArg Subtype.val h)
    obtain rfl : i = j := e.injective (Subtype.ext (by
      simpa only [he, QuotientGroup.mk_mul_of_mem _ (inv_mem (hτ.mem _))] using QuotientGroup.eq.2 (hτ.le h)))
    rw [hτ.inj a b (by simpa using inv_mem (n _ (hτ.mem a) _ (inv_mem (hτ.mem b)) (by simpa [mul_assoc] using h)))]
  · obtain ⟨i, hi⟩ := e.surjective ⟨↑s.1.out, (isOff_out ht hK _).2 s.2⟩
    have m : s.1.out⁻¹ * σ i ∈ K := QuotientGroup.eq.1 ((congrArg Subtype.val hi).symm.trans (he i))
    obtain ⟨a, ha⟩ := hτ.surj _ m
    exact ⟨(i, a), Subtype.ext (Eq.trans (QuotientGroup.eq.2 (by rw [← mul_assoc]; exact n _ (inv_mem (hτ.mem a)) _ m ha)).symm s.1.out_eq)⟩

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {W : Type} [CommRing W] [CA.IsCNL W] [PComplete p W]
  {χ : K.toSubgroup →* (𝕌 p)ˣ} {Δ : (ι → 𝔾 p) → Iwasawa W (Cl K.toSubgroup T)}

variable (t Δ) in
def IsUniversalGaloisForm : Prop := ∃ z ∈ etale t T, Gal.IsGal (Iwasawa W (Cl K.toSubgroup T)) (MatRep.ofChar (universalChar W K.toSubgroup T)) T (etale t T) z Δ

theorem IsUniversalGaloisForm.norm (h : IsUniversalGaloisForm t Δ) (ht : t.Good) (hK : t.Over K) (hT : IsLevel K T) (hw : w ∉ T) {φ : K.toSubgroup} (hφ : w.IsFrob K φ)
    {Δ' : (ι → 𝔾 p) → Iwasawa W (Cl K.toSubgroup (T ∪ w.prime K))} (h' : IsUniversalGaloisForm t Δ') :
    ∃ u, IsUnit u ∧ ∀ (R : Type) [CommRing R] [Algebra (𝕌 p) R] (f : Iwasawa W (Cl K.toSubgroup T) →+* R) (f' : _ →+* R) (c : ι → 𝔾 p →₀ 𝕌 p),
      (∀ x, f (lower K.toSubgroup W Set.subset_union_left x) = f' x) → (∀ i, ∀ g ∈ (c i).support, f (universalChar W K.toSubgroup T (inK _ g)) = 1) →
      ap f' Δ' c = f u * (f (1 - of W (toCl _ T φ)) * ap f Δ c) := by
  have hT' := hT.union (w.isPrimeSet_prime K)
  have := zpFinite hT
  have := zpFinite hT'
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨z', hz', h'⟩ := h'
  have st := (primeSet_etale ht hK hT').stable
  let j := (lower K.toSubgroup W (Set.subset_union_left (s := T) (t := w.prime K))).toRingHom
  have : IsLocalHom j := local_push _
  have a := h.level hT.stable hT'.stable (primeSet_etale ht hK hT).stable (fun _ h => h.1) Set.subset_union_left hz (isRep_universalChar W hT)
    (v := fun _ : Unit => w) ⟨fun _ => ⟨.inr ⟨1, one_mem _, one_smul _ _⟩, hw⟩, fun v k => ⟨(), k.1.resolve_left k.2⟩, by simp⟩ fun _ => hφ
  have b := h'.map hT'.toIsPrimeSet st (isRep_universalChar W hT') j j fun _ => rfl
  rw [show (MatRep.ofChar (universalChar W K.toSubgroup _)).map j = .ofChar (universalChar W K.toSubgroup T) from
    MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [j]] at b
  rw [show etale t T ∪ (T ∪ w.prime K) \ T = etale t (T ∪ w.prime K) from Set.ext fun v => by
    have : v ∈ above p t.conn → v ∈ T := fun h => hT.pPlaces_subset (conn_subset h)
    simp only [Set.mem_union, Set.mem_diff]; clear * - this; tauto] at a
  obtain ⟨u, H⟩ := GaloisFormGerms.compare p a b (.refl _)
  refine ⟨u, u.isUnit, fun R _ _ f f' c e hc => ?_⟩
  have := H R f c c (fun _ => 1) fun M _ _ _ _ hM b hb i => (comb_congr fun g hg =>
    sym_base hb st hz' ⟨.inl hz.1, hz.2⟩ fun x => by rw [ofChar_eq, hM _ 1 ((hc i g hg).trans (map_one _).symm), one_smul]).trans (one_smul _ _).symm
  simpa only [ap, Function.comp_def, show ∀ x, f (j x) = f' x from e, Finset.prod_const_one, mul_one, Fintype.prod_unique, map_mul, Gal.app_mul,
    show MatRep.ofChar (universalChar W K.toSubgroup T) φ () () = of W (toCl _ T φ) by simp] using this

variable [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [Coef p W]

variable (W) in
theorem ser_one (hχ : IsCh T χ) {s g : 𝔾 p} (o : IsOff t s) {l} (hl : l ∈ V t K T) (hg : g ∈ (s⁻¹ • B.place 1).D ⊓ χ.ker.map K.toSubgroup.subtype) :
    g ∈ K ∧ ser (pt W T χ) l (universalChar W K.toSubgroup T (inK _ g)) = 1 := by
  have := zpFinite hχ.level
  obtain ⟨d, g, e : χ g = 1, rfl⟩ := hg
  exact ⟨g.2, by simp [hχ.pt_of, e, hl _ o.mixed g d, bin]⟩

theorem exists_ker (hχ : IsCh T χ) : ∃ L : LimitField p, χ.ker.map K.toSubgroup.subtype = L.toSubgroup :=
  ⟨⟨_, K.isOpen.isOpenMap_subtype_val _ hχ.isOpen⟩, rfl⟩

theorem sym_sen {R M : Type} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module (𝕌 p) M] [SMulCommClass R (𝕌 p) M]
    {ρ : MatRep K.toSubgroup Unit R} {b z z'} (hb : b ∈ ρ.H1 R T S M) (hZ : IsStable K S) (hz : z ∈ S) (hz' : z' ∈ S)
    (j : ℤ_[p] →+* R) (hj : ∀ a (x : M), j a • x = Z.ofZp p a • x) (hχ : IsCh T χ) {s s' c c'} (k : K.toSubgroup) (e : s' = s * k.1⁻¹)
    (h : Sen B (χ.ker.map K.toSubgroup.subtype) s c) (h' : Sen B (χ.ker.map K.toSubgroup.subtype) s' c') (o : IsOff t s) (o' : IsOff t s')
    (fix : ∀ s, IsOff t s → ∀ g ∈ (s⁻¹ • B.place 1).D ⊓ χ.ker.map K.toSubgroup.subtype, ∀ x : M, ρ (inK _ g) () () • x = x) :
    Finsupp.linearCombination (𝕌 p) (fun g => b (z', inK K.toSubgroup g • z') ()) c' =
      ρ k () () • Finsupp.linearCombination (𝕌 p) (fun g => b (z, inK K.toSubgroup g • z) ()) c := by
  have cj := h.conj (k := k) (N' := χ.ker.map K.toSubgroup.subtype) (by rintro _ ⟨g, hg, rfl⟩; exact ⟨_, χ.normal_ker.conj_mem g hg k, rfl⟩)
  have le := Subgroup.map_subtype_le χ.ker
  obtain ⟨L, hL⟩ := exists_ker hχ
  rw [hL] at cj le h h' fix
  rw [← e] at cj
  have co := IsSymbol.cocycle hb (fun g => hZ g g.2) hz'
  have ik (g : ↥((s'⁻¹ • B.place 1).D ⊓ L.toSubgroup)) : inK K.toSubgroup g = Subgroup.inclusion (inf_le_right.trans le) g := dif_pos (le g.2.2)
  rw [h'.agree cj j hj, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.smul_sum]
  · refine Finsupp.sum_congr fun g hg => ?_
    have f := fix s o g (h.mem g hg)
    obtain ⟨g, rfl⟩ : ∃ x : K.toSubgroup, x.1 = g := ⟨⟨g, le (h.mem g hg).2⟩, rfl⟩
    rw [smul_comm, sym_base (z' := k⁻¹ • z') hb hZ hz (hZ _ k⁻¹.2 _ hz') f, ← sym_equiv hb, Function.comp,
      show k.1 * g.1 * k.1⁻¹ = (k * g * k⁻¹).1 from rfl]
    simp only [inK_coe, smul_inv_smul, mul_smul]
  · intro g g'
    rw [ik (g * g'), map_mul, co.mul, Gal.ArtinFormalism.tensor_one, ← ik, ← ik, Pi.add_apply, Pi.smul_apply, fix s' o' g g.2]
  · simp only [ik]
    exact (co.cont.map (.proj ())).comp (continuous_inclusion (inf_le_right.trans le))

theorem IsUniversalGaloisForm.sim (h : IsUniversalGaloisForm t Δ) {Δ' : (ι' → 𝔾 p) → Iwasawa W (Cl K.toSubgroup T)} (h' : IsUniversalGaloisForm t Δ') (ht : t.Good) (a : At t T χ)
    (l : Lists t K σ) (l' : Lists t K σ') {c : ι → _} {c' : ι' → _} (s : ∀ i, Sen B (χ.ker.map K.toSubgroup.subtype) (σ i) (c i))
    (s' : ∀ i, Sen B (χ.ker.map K.toSubgroup.subtype) (σ' i) (c' i)) :
    Sim t (fun l => ap (ser (pt W T χ) l) Δ' c') fun l => ap (ser (pt W T χ) l) Δ c := by
  have := zpFinite a.level
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨z', hz', h'⟩ := h'
  obtain ⟨⟨e, he⟩, e', he'⟩ := And.intro l l'
  obtain ⟨u, H⟩ := GaloisFormGerms.compare p h h' (e'.trans e.symm)
  let k (i) : K.toSubgroup := ⟨(σ' (e'.symm (e i)))⁻¹ * σ i, QuotientGroup.eq.1 (by rw [← he, ← he', e'.apply_symm_apply])⟩
  refine ⟨_, norm_unit (a.smooth (W := W)) (u.isUnit.mul (IsUnit.prod_univ_iff.2 fun i => (universalChar W K.toSubgroup T (k i)).isUnit)),
    fun d hd => ⟨_, constantCoeff_ser _ d _, H _ _ c c' _ fun M _ _ _ _ hM b hb i => ?_⟩⟩
  rw [← ofChar_eq]
  refine sym_sen hb (primeSet_etale ht a.le a.level).stable hz hz' ((algebraMap W _).comp (algebraMap _ W)) (fun x => hM _ _ ?_) a.toIsCh (k i)
    (by simp [k]) (s i) (s' (e'.symm (e i))) (l.off ht a.le _) (l'.off ht a.le _) fun s o g hg x =>
    by rw [ofChar_eq, hM _ 1 ((ser_one W a.toIsCh o hd hg).2.trans (map_one _).symm), one_smul]
  rw [RingHom.comp_apply, ser_algebraMap, Coef.zp]; rfl

theorem along_eq {fr : Frame t K} (Δ : fr.Form T W) (f c) : along Δ f c = fun l => ap (ser f l) Δ c := by
  ext l n; simp [along, ap_eq, Gal.app]

end ArtinSoluble.C.Mix.GaloisFormGerms
