import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CharacterTransfer.TransferDegree

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative PadicInt
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b : Cusp₂ S} {n : ℕ}
theorem l2_main (fs : FreeExponentKernel) (k : LayerProperties S O) (o : IsOpen (O : Set P)) {T : Finset (Cusp₂ S)} (v : IsCuspTransversal O T) (l : 3 ≤ T.card) (ma : a ∈ T) (mb : b ∈ T) (t : ¬ SameCuspClass O a b) : IsGenusZeroSubgroup S (sb O a b n) := by
  have g := fun j : ℕ => pow_mem (k.gm a) j
  have ab : a ≠ b := fun h => t (h ▸ .rfl)
  have U : ∀ c ∈ T, ∀ d ∈ T, SameCuspClass O c d → c = d := fun c u d w h => (v c).unique ⟨u, .rfl⟩ ⟨w, h⟩
  have ma' := Finset.mem_erase.2 ⟨ab, ma⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (T.erase b).erase a := ⟨_, rfl⟩
  have mR : ∀ c, c ∈ R ↔ c ≠ a ∧ c ≠ b ∧ c ∈ T := fun c => by simp [hR]
  have tR : ∀ c : R, ThreeDistinctCuspClasses O a b c := fun c => have := (mR _).1 c.2; ⟨t, mt (U _ this.2.2 _ ma) this.1, mt (U _ this.2.2 _ mb) this.2.1⟩
  have tR' : ∀ (c : R) (j : ℕ), ThreeDistinctCuspClasses O a b (gn O a ^ j • c.1) := fun c j => (tR c).cl ⟨_, g j, rfl⟩
  let χ : O →* Multiplicative (ZMod (p ^ n)) := MonoidHom.mk' (fun y => ofAdd (toZModPow n (ps O a b y))) fun x y => by
    rw [← ofAdd_add, ← map_add, ← (k.ps a b).2.1 _ x.2 _ y.2]; rfl
  have lc : IsLocallyConstant χ := ((isLocallyConstant_toZModPow₅ n).comp_continuous (continuousOn_iff_continuous_domRestrict.1 (k.ps a b).1)).comp ofAdd
  have ker : sb O a b n = χ.ker.map O.subtype := Subgroup.ext fun y => by
    have : ∀ x : O, x ∈ χ.ker ↔ (p : ℤ_[p]) ^ n ∣ ps O a b x := fun x => by rw [← Ideal.mem_span_singleton, ← ker_toZModPow]; rfl
    rw [k.mem]
    exact ⟨fun h => ⟨⟨y, h.1⟩, (this _).2 h.2, rfl⟩, fun ⟨x, h, e⟩ => e ▸ ⟨x.2, (this _).1 h⟩⟩
  let f : Option (R × Fin (p ^ n)) → Cusp₂ S := fun i => i.elim a fun j => gn O a ^ j.2.1 • j.1.1
  have fb : ∀ i, ¬ SameCuspClass (sb O a b n) (f i) b := by
    rintro (_ | ⟨c, j⟩) h
    exacts [t (h.mono (coveringSubgroup_le n)), (tR' c j).2.2 (h.mono (coveringSubgroup_le n))]
  have ff : ∀ i j, SameCuspClass (sb O a b n) (f i) (f j) → i = j := by
    rintro (_ | ⟨c, i⟩) (_ | ⟨d, j⟩) h
    · rfl
    · exact ((tR' d j).2.1 (h.symm.mono (coveringSubgroup_le n))).elim
    · exact ((tR' c i).2.1 (h.mono (coveringSubgroup_le n))).elim
    obtain rfl : c = d := Subtype.ext (U _ ((mR _).1 c.2).2.2 _ ((mR _).1 d.2).2.2 ((SameCuspClass.symm ⟨_, g i, rfl⟩).trans ((h.mono (coveringSubgroup_le n)).trans ⟨_, g j, rfl⟩)))
    rw [show i = j from l2_inj k (tR c) h]
  have fi : Function.Injective f := fun i j h => ff i j (h ▸ .rfl)
  have nb : b ∉ Finset.univ.image f := fun h => by obtain ⟨i, -, e⟩ := Finset.mem_image.1 h; exact fb i (by rw [e]; exact .rfl)
  have mf : ∀ i, f i ∈ insert b (Finset.univ.image f) := fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ i))
  refine ⟨?_, insert b (Finset.univ.image f), b, fun c => existsUnique_of_exists_of_unique ?_ ?_, ?_, Finset.mem_insert_self _ _, ?_, fun e ψ h => ?_⟩
  · rw [ker]; exact o.isOpenMap_subtype_val _ (lc.isOpen_fiber 1)
  · obtain ⟨d, ⟨u, w⟩, -⟩ := v c
    by_cases x : d = a
    · exact ⟨_, mf none, k.fst t n (x ▸ w)⟩
    by_cases x' : d = b
    · exact ⟨_, Finset.mem_insert_self _ _, k.snd t n (x' ▸ w)⟩
    obtain ⟨y, m, rfl⟩ := w
    obtain ⟨j, q, s⟩ := l2_s (n := n) k t m
    exact ⟨_, mf (some (⟨d, (mR _).2 ⟨x, x', u⟩⟩, ⟨j, q⟩)), _, s, show _ = _ • gn O a ^ j • d by rw [mul_smul, inv_smul_smul]⟩
  · rintro x y ⟨u, u'⟩ ⟨w, w'⟩
    have := u'.symm.trans w'
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at u w
    obtain u | ⟨i, u⟩ := u <;> obtain w | ⟨j, w⟩ := w
    · exact u.trans w.symm
    · exact (fb j (by rw [w]; exact this.symm.trans (by rw [u]; exact .rfl))).elim
    · exact (fb i (by rw [u]; exact this.trans (by rw [w]; exact .rfl))).elim
    · rw [← u, ← w, ff i j (by rwa [u, w])]
  · have : 0 < R.card := by rw [hR, Finset.card_erase_of_mem ma', Finset.card_erase_of_mem mb]; omega
    have := mul_pos this (pow_pos (Fact.out : p.Prime).pos n)
    rw [Finset.card_insert_of_notMem nb, Finset.card_image_of_injective _ fi]
    simp only [Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    omega
  · rw [isFreeProPOn_reindex_iff f fi _ (fun c => by simp [Finset.erase_insert nb])]
    have := (isFreeProPOn_reindex_iff (fun i : Option R => i.elim a Subtype.val) (by
      rintro (_ | c) (_ | d) h
      exacts [rfl, (((mR _).1 d.2).1 h.symm).elim, (((mR _).1 c.2).1 h).elim, congrArg _ (Subtype.ext h)]) (T.erase b) (fun c => ⟨fun h => if x : c = a then ⟨none, x.symm⟩ else
        ⟨some ⟨c, hR ▸ Finset.mem_erase.2 ⟨x, h⟩⟩, rfl⟩, by
      rintro ⟨_ | d, rfl⟩
      exacts [ma', Finset.mem_erase.2 ((mR _).1 d.2).2]⟩) (gn O)).1 (k.free T v b mb)
    convert fs p n P R O _ _ χ this lc (fun i y e => ?_) ker using 2 with i
    · obtain _ | ⟨c, j⟩ := i
      · exact ((k.ram a b n t a).2 fun x => x.2.1 .rfl).1
      · exact ((k.ram a b n t _).1 (tR' c j)).trans (cuspGenerator_smul_eq_conj (g _) _)
    · show ofAdd (toZModPow n (ps O a b y)) = _
      rw [e, (k.ps a b).2.2]
      obtain _ | c := i
      · simp [dv, t, SameCuspClass.rfl]
      · simp [(tR c).dv]
  · obtain ⟨e', Ψ, h', x, y, z⟩ := l2_tr k t h
    have := k.sum T e' Ψ v h'
    rw [← Finset.add_sum_erase _ _ mb, ← Finset.add_sum_erase _ _ ma', ← hR, ← Finset.sum_coe_sort, Finset.sum_congr rfl fun c _ => z _ (tR c), x, y, ← Finset.mul_sum, ← mul_add, ← mul_add] at this
    rw [Finset.sum_insert nb, Finset.sum_image fun _ _ _ _ h => fi h, Fintype.sum_option, Fintype.sum_prod_type]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (prime_p (p := p)).ne_zero)
theorem l2_of (fs : FreeExponentKernel) (l1 : L1) : L2 := fun p _ m P _ _ _ S O a b n g t => by
  obtain ⟨T, -, v, l, -⟩ := g.2
  obtain ⟨a', ⟨x, x'⟩, -⟩ := v a
  obtain ⟨b', ⟨y, y'⟩, -⟩ := v b
  rw [coveringSubgroup_congr x' y']
  exact l2_main fs (l1 p m P S O g) g.1 v l x y fun h => t ((x'.trans h).trans y'.symm)
end ProPGrothendieck.AbsoluteGenusZero
