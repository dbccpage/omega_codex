import Gln.ArtinConjecture.AllFields.BaseChange.GenericPoints.Induction
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Torus
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
noncomputable section
namespace ArtinAllFields.BaseChange₃.Gen
open ArtinSoluble Iwasawa Fld Fld.Lev IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {S' : F'.Lev} {N n : ℕ}
  {O R Ω : Type} [CommRing O] [IsCoef p O] [CommRing R] [Field Ω] [CharP Ω p] {Th : Theory E O} {ψ : F.G → ℤ_[p]} {w₀ : Place p}

theorem p_mem (I : Ideal (Iwasawa Ω (S.Tor N))) : (p : Iwasawa Ω (S.Tor N)) ∈ I := by
  rw [← map_natCast (algebraMap Ω _), CharP.cast_eq_zero, map_zero]; exact zero_mem _

theorem tors_nrm (h : ψ ∈ S.homs ℤ_[p]) {a : S.H} (ha : IsOfFinOrder a) : a ∈ nrm S (bar ψ) := fun v => by
  have : comp S ψ v a = 0 :=
    ((MonoidHom.mk' (fun a => Multiplicative.ofAdd (comp S ψ v a)) (comp_mul h v)).isOfFinOrder ha).eq_one'
  exact (congrArg PadicInt.toZMod this).trans (map_zero _)
theorem tors_seen (h : ψ ∈ S.homs ℤ_[p]) {t : S.Tor (N + 1)} (ht : IsOfFinOrder t) : t ∈ seen S (bar ψ) w₀ N :=
  fun i v => .inl (tors_nrm h (ht.apply i) v)
theorem emb_seen (h : ψ ∈ S.homs ℤ_[p]) {a} (ha : a ∈ nrm S (bar ψ)) (j) : S.emb j a ∈ seen S (bar ψ) w₀ N := fun i v => .inl (by
  rw [Sd.emb_apply]; split_ifs; exacts [ha v, tors_nrm h .one v])
theorem loc_seen (h : ψ ∈ S.homs ℤ_[p]) (g) : S.emb 0 (S.loc w₀ g) ∈ seen S (bar ψ) w₀ N := by
  by_cases hg : g ∈ w₀.D ⊓ F.G; swap
  · rw [S.loc_of_not_mem_D hg, map_one]; exact tors_seen h .one
  intro i v
  rw [Sd.emb_apply]; split_ifs with hi; swap; · exact .inl (tors_nrm h .one v)
  by_cases hv : v.1 = F.prime w₀; · exact .inr ⟨hi, hv⟩
  exact .inl ((congrArg PadicInt.toZMod ((comp_loc h v (g := ⟨g, hg.2⟩) hg.1).trans (if_neg hv))).trans (map_zero _))

theorem drop_pow {I : Ideal (Iwasawa Ω (S.Tor N))} {A B : Set (S.Tor N)} (h : maximalIdeal _ ≤ I ⊔ tors Ω _ ⊔ augIdeal Ω A)
    (ht : ∀ t, IsOfFinOrder t → t ∈ A) (H : ∀ t ∈ A, ∃ a ∈ B, ∃ b, t = a * b ^ p) : maximalIdeal _ ≤ I ⊔ augIdeal Ω B := by
  have : CharP (Iwasawa Ω (S.Tor N)) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (p_mem ⊥)
  have key : ∀ t ∈ A, of Ω t - 1 ∈ I ⊔ augIdeal Ω B ⊔ maximalIdeal _ ^ 2 := fun t ht => by
    obtain ⟨a, ha, b, e⟩ := H t ht
    rw [← Sd.character_eq_one_iff_sub_one_mem, e, map_mul, Sd.character_eq_one_iff_sub_one_mem.2 (Ideal.mem_sup_left (Ideal.mem_sup_right (of_sub_one_mem_augIdeal ha))), one_mul,
      Sd.character_eq_one_iff_sub_one_mem, show of Ω (b ^ p) - 1 = (of Ω b - 1) ^ p by rw [sub_pow_char, map_pow, one_pow]]
    exact Ideal.mem_sup_right (Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le (Ideal.pow_mem_pow (CutAux.of_sub_one_mem b) p))
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) (h.trans ?_)
  rw [smul_eq_mul, ← pow_two]
  exact sup_le (sup_le (le_sup_left.trans le_sup_left) (augIdeal_le.2 fun t h => key t (ht t h))) (augIdeal_le.2 key)

theorem cuts_radical {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {I : Ideal A}
    (h : ∀ K : Ideal A, K.IsRadical → I ≤ K → ∃ r, Cuts K n r) : ∃ r, Cuts I n r := by
  have := h _ I.radical_isRadical I.le_radical
  rw [exists_cuts_iff, ringKrullDim_quotient] at this ⊢
  rwa [PrimeSpectrum.zeroLocus_radical] at this

theorem conj_pow (S : F.Lev) {g : 𝔾 p} (hg : ∀ a ∈ F.G, g * a * g⁻¹ ∈ F.G) (hS : ∀ w ∈ S, g • w ∈ S) (m : ℕ) :
    ∃ hm, ∀ (j : Fin N) a, S.emb j (S.levelConjugationHom S (g ^ m) hm a) = (⇑(torMap N (S.levelConjugationHom S g hg)))^[m] (S.emb j a) := by
  induction m with
  | zero =>
    refine ⟨by simp, fun j a => congrArg _ (S.eq_of_loc _ (.id _) (fun w hw a ha => ?_) a)⟩
    rw [S.levelConjugationHom_loc S _ hw ha.2]; simp
  | succ m ih =>
    obtain ⟨hm, ih⟩ := ih
    refine ⟨fun a ha => by simpa [pow_succ, mul_assoc] using hm _ (hg a ha), fun j a => ?_⟩
    rw [Function.iterate_succ_apply, torMap_emb, ← ih]
    refine congrArg _ (S.eq_of_loc _ ((S.levelConjugationHom S _ hm).comp (S.levelConjugationHom S g hg)) (fun w hw a ha => ?_) a)
    rw [ContinuousMonoidHom.comp_toFun, S.levelConjugationHom_loc S _ hw ha.2, S.levelConjugationHom_loc S _ hw ha.2, S.levelConjugationHom_loc S _ (hS w hw) (hg a ha.2)]
    simp only [pow_succ, mul_smul, mul_inv_rev, mul_assoc]

theorem chr_sub_one (x : Pt O (S.Tor N) R) (t) : x (of O t - 1) = (x.chr t : R) - 1 := by rw [map_sub, map_one, Pt.coe_chr]

theorem norm_U (le : F' ≤ F) {a} (h : a ∈ (S.above le).U) : (S.above le).mapH S le a ∈ S.U := by
  rw [mem_U] at h ⊢
  rw [(S.above le).art_mapH_eq_map_art S le rfl, h, map_one]

variable [CA.IsCNL R] [PComplete p R] [Infinite Ω]

def Bounds (Th : Theory E O) (x : Pt O (S.Tor (N + 1)) R) (y : R →+* Ω) (Z : S.H → Prop) : Prop :=
  ∀ (A : Set (S.Tor (N + 1))) (B : Fin (N + 1) → Set S.H), (∀ j, ∀ b ∈ B j, S.emb j b ∈ A) → ∀ m r : Fin (N + 1) → ℕ,
    CutsCl S (B 0) (m 0) (r 0) →
    (∀ i j, i < j → ∀ 𝔭, 𝔭 = S.ratios x.centre i j → S.zeta ∈ 𝔭 → (∃ a ∈ S.U, a ∈ B j ∧ S.zetaDifferential (S.kummerClass a) ∉ 𝔭) ∧
      ∃ a ∈ S.U, a ∈ B j ∧ Z a ∧ CutsLink S 𝔭 a (B j) (m j) (r j)) →
    Cuts ((Th.sheet x.taylor).map (mapCoeff _ y) ⊔ augIdeal Ω A) (∑ j, m j) (∏ j, r j)

variable {x : Pt O (S.Tor (N + 1)) R} {y : R →+* Ω}

theorem bounds (P : Th.ComplexesTheorems) (hx : S.IsChart x) (hy : RingHom.ker y = Th.sheet x ⊔ Ideal.span {(p : R)}) (hS : S.Large) (hS' : S'.Large)
    (f : S'.H →ₜ* S.H) (hs : S'.IsSeedPt (x.pull (torMap _ f)).centre) (fU : ∀ a ∈ S'.U, f a ∈ S.U)
    (hU : ∀ a ∈ S.U, ∃ b ∈ S'.U, f b = a ^ p ^ n) : Bounds Th (x.pull (torMap _ f)) y fun a => IsOfFinOrder (f a) := by
  intro A B hB m r c0 c
  choose a _ ha using fun j : Fin N => hx.near.seed.exists_isT hS j.succ
  have reg := P.regular hS hx ha
  generalize ht : (Fin.cons (p : R) fun j => (x.chr (S.emb j.succ (a j)) : R) - 1 : Fin (N + 1) → R) = t at reg
  have t0 : t 0 = p := by simp [← ht]
  have ts : ∀ j : Fin N, t j.succ = x.chr (S.emb j.succ (a j)) - 1 := by simp [← ht]
  let 𝔤 := fun j => Th.sheet x ⊔ Ideal.span (t '' {i | i = 0 ∨ j < i})
  have pr : ∀ j, (𝔤 j).IsPrime ∧ (p : R) ∈ 𝔤 j := fun j =>
    have : IsRegularLocalRing (R ⧸ 𝔤 j) := (reg _).1
    ⟨(Ideal.Quotient.isDomain_iff_prime _).1 (by apply RegularLocalRings.isDomain), Ideal.mem_sup_right (Ideal.subset_span ⟨0, .inl rfl, t0⟩)⟩
  have gU : ∀ i j, (∀ k : Fin N, j ≤ k.succ → i < k.succ) → (S'.GlobalCharacterIdeal O j).map (x.pull (torMap _ f)) ≤ 𝔤 i := fun i j H =>
    Sheet.map_globalCharacterIdeal_le_iff.2 fun b hb => by
      rw [Pt.chr_pull, torMap_emb]
      refine Sheet.map_globalCharacterIdeal_le_iff.1 ((P.globalCharacterIdeal_le_sup_span hS hx.near ha j).trans (sup_le_sup_left (Ideal.span_mono ?_) _)) _ (fU b hb)
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨k.succ, .inr (H k hk), ts k⟩
  rw [← map_fib]
  refine chain P hS' _ hs 𝔤 pr (fun i j le => sup_le_sup_left (Ideal.span_mono (Set.image_mono fun k => Or.imp_right le.trans_lt)) _)
    (gU _ _ fun k _ => k.succ_pos) (fun i j lt => ⟨gU _ _ fun _ => lt.trans_le, fun H => ?_⟩) A B hB m r c0
    (fun i j lt 𝔭 e z => (c i j lt 𝔭 e z).imp_right fun ⟨b, b1, b2, b3, b4⟩ => ⟨b, b1, b2, ?_, b4⟩) y
    (by simp [hy, 𝔤, (Fin.le_last _).not_gt, t0])
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt lt)
    obtain ⟨b, hb, e⟩ := hU _ (ha j).1
    have := Sheet.map_globalCharacterIdeal_le_iff.1 H b hb
    rw [Pt.chr_pull, torMap_emb, e, map_pow, map_pow, Units.val_pow_eq_pow_val] at this
    exact (reg {i | i = 0 ∨ j.succ < i}).2 j.succ (by simp) (Ideal.mem_sup_left (ts j ▸ sub_one_mem_of_pow (pr _).1.isRadical (pr _).2 this))
  · rw [Pt.chr_pull, torMap_emb, ← chr_sub_one]
    exact tors_le_of (p := p) ((pr j).1.comap x).isRadical (by rw [Ideal.mem_comap, map_natCast]; exact (pr j).2)
      (of_sub_one_mem_augIdeal ((S.emb j).toMonoidHom.isOfFinOrder b3))

variable {Z : S.H → Prop} {A : Set (S.Tor (N + 1))} {B B₀ : Set S.H}

theorem Bounds.embed (H : Bounds Th x y Z) (c0 : CutsCl S B₀ 0 1) (h0 : ∀ b ∈ B₀, S.emb 0 b ∈ A) (hB : ∀ j, ∀ b ∈ B, S.emb j b ∈ A)
    (c : ∀ i j, i < j → ∀ 𝔭, 𝔭 = S.ratios x.centre i j → S.zeta ∈ 𝔭 → (∃ a ∈ S.U, a ∈ B ∧ S.zetaDifferential (S.kummerClass a) ∉ 𝔭) ∧
      ∃ a ∈ S.U, a ∈ B ∧ Z a ∧ CutsLink S 𝔭 a B 0 1) : maximalIdeal _ ≤ (Th.sheet x.taylor).map (mapCoeff _ y) ⊔ augIdeal Ω A := by
  have := H A (Fin.cons B₀ fun _ => B) (Fin.cases h0 fun j => hB _) (fun _ => 0) (fun _ => 1) c0 fun i j lt => by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt lt)
    exact c i _ lt
  rwa [Finset.sum_const_zero, Finset.prod_const_one, cuts_zero_one] at this

theorem Bounds.dim (H : Bounds Th x y Z) (hs : S.IsSeedPt x.centre) {d} (c0 : ∃ r, CutsCl S B₀ d r) {K}
    (hK : (Th.sheet x.taylor).map (mapCoeff _ y) ≤ K) (h0 : ∀ b ∈ B₀, of Ω (S.emb 0 b) - 1 ∈ K) (hB : ∀ j, ∀ b ∈ B, of Ω (S.emb j b) - 1 ∈ K)
    (hS : S.Large) (c : ∀ i j, i < j → ∀ 𝔭, 𝔭 = S.ratios x.centre i j → S.zeta ∈ 𝔭 →
      ∃ a ∈ S.U, a ∈ B ∧ Z a ∧ ∃ m r, m + 1 = d ∧ CutsLink S 𝔭 a B m r) : ∃ r, Cuts K ((N + 1) * d) r := by
  choose b _ hb using fun j : Fin N => hs.exists_isT hS j.succ
  choose i hi l un using fun j : Fin N => hs.seed j.succ j.succ_pos
  choose a a1 a2 a3 m r e a4 using fun j => c _ _ (hi j) _ rfl (l j).zeta_mem
  obtain ⟨r0, c0⟩ := c0
  have := H {t | of Ω t - 1 ∈ K ⊔ Ideal.span (Set.range fun j : Fin N => of Ω (S.emb j.succ (b j)) - 1)}
    (Fin.cons B₀ fun j => insert (b j) B) (Fin.cases (fun t ht => Ideal.mem_sup_left (h0 t ht)) fun j => by
      rintro t (rfl | ht)
      exacts [Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩), Ideal.mem_sup_left (hB _ t ht)])
    (Fin.cons d m) (Fin.cons r0 r) c0 (by
      rintro k j lt _ rfl z
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt lt)
      simp only [Fin.cons_succ]
      refine ⟨⟨b j, (hb j).1, .inl rfl, (hb j).2 k lt z⟩, a j, a1 j, .inr (a2 j), a3 j, ?_⟩
      rw [un j k lt z]
      exact fun Ω _ _ _ x hx => (a4 j Ω x hx).of_le (sup_le_sup_right (sup_le_sup_left
        (Ideal.span_mono (Set.image_mono (Set.image_mono (Set.subset_insert _ _)))) _) _))
  have := Cuts.of_sup (I := K) (fun j : Fin N => CutAux.of_sub_one_mem (S.emb j.succ (b j)))
    (this.of_le (sup_le (hK.trans le_sup_left) (augIdeal_le.2 fun _ => id)))
  refine ⟨_, this.mono le_rfl ?_ le_rfl⟩
  have : ∑ j, (m j + 1) = N * d := by simp [e]
  simp [Finset.sum_add_distrib] at this
  rw [Fin.sum_cons]; linarith

theorem comap_le_seed (P : Th.ComplexesTheorems) (hx : S.IsChart x) (hS : S.Large) {𝔱} (ht : S.IsSeedPt 𝔱) (le : 𝔱 ≤ x.centre) :
    (Th.sheet x ⊔ Ideal.span {(p : R)}).comap x ≤ 𝔱 := by
  have := ht.prime
  have gd {A : Type} [CommRing A] (f : A →+* R) (hf : f.Flat) (T : Ideal A) [T.IsPrime] (le : T ≤ (maximalIdeal R).comap f) :
      (T.map f).comap f ≤ T := by
    algebraize [f]
    obtain ⟨Q, -, -, e⟩ := Ideal.exists_ideal_le_liesOver_of_le (q := (maximalIdeal R).under A) (maximalIdeal R) le
    exact (Ideal.comap_mono (Ideal.map_le_iff_le_comap.2 e.over.le)).trans e.over.ge
  refine (Ideal.comap_mono (sup_le ?_ ?_)).trans (gd x hx.flat 𝔱 le)
  · exact le_sup_left.trans ((P.sheet_sup_sums hS hx.near).le.trans (Ideal.map_mono (sup_le (sup_le
      ((iSup_le IU_le_eis_ideal).trans ht.eis_le) (Sheet.tors_le ht)) (le_sup_right.trans ((hx.near.seed.iff_of_le le).1 ht)))))
  · rw [Ideal.span_singleton_le_iff_mem, ← map_natCast x]; exact Ideal.mem_map_of_mem _ (ht.eis_le p_mem_eis)

theorem primes_nonempty (hS : S.Large) : Nonempty S.primes := by
  obtain ⟨w, hw, -⟩ := hS.witness
  exact ⟨F.prime w, S.prime_mem_primes.2 (S.isLevel.2 (E.P_subset hw))⟩
end ArtinAllFields.BaseChange₃.Gen
