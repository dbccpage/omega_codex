import Gln.GaussianModel.AllRanks.Code.Cells
import Gln.GaussianModel.AllRanks.Code.Grid
import Gln.GaussianModel.AllRanks.Transport.IntegralGrid

noncomputable section
namespace Grand.Code
open GaussianFoundations GaussianFoundations.Laurent Maass RamanujanBound Lin.Sub Finset Function
open scoped Pointwise

variable {L : Lin} [Tensor L] [Complete L] [Products L] {c J κ : Type} [Fintype c] [Fintype J] [Fintype κ] [Nonempty κ]

theorem Matches.pigeon {ι : J → Type} [∀ j, Finite (ι j)] (e : ∀ j, ι j ↪ κ) {W R η} (h : Matches W (J ⊕ Option κ) R η) {Φ : Type*} {p : Φ → c → Op L}
    {V : Set Φ} (sub : ∀ u ∈ W, ∃ f ∈ V, p f = u) :
    Transport.Pigeon p V ι R (η * (Fintype.card κ * (1 + 2 * Fintype.card κ * (Fintype.card κ + 1)))) := by
  intro G P S T δ cS cT oV oG oP le small
  have oW : ∀ u ∈ W, ∀ v, Lies T (u v) := fun u m => let ⟨f, m, e⟩ := sub u m; e ▸ oV f m
  have keep {Y : L.Sub κ} (o : On Tᶜ Y) {X} (l : X ≤ Y.left c) : (W.sup fun u => (act fun p : κ × c => u p.2).image X) ≤ Y.left c :=
    Finset.sup_le fun u m => Lin.Map.image_le_iff.2 fun x k => Lin.Map.mem_preimage.2 (mem_left.2 fun v =>
      Op.apply_mem (On.indep_compl (Op.lies_iff.1 (oW u m v)) o).symm (mem_left.1 (l k) v))
  let f (j) : Mat (κ × c) (ι j × c) := .pull (Prod.map (e j) id)
  let P' (a) := Sum.elim (fun j => (P a j).comap (f j) ⊓ (G.pow κ).left c) fun o : Option κ => (G.map (lineAt o)).left c
  have oP' (a) : ∀ j, On Tᶜ (P' a j) := Sum.rec (fun j => (On _).inf ((On _).comap (oP a j)) ((On _).left ((On _).pow oG))) fun _ => (On _).left ((On _).map oG)
  obtain ⟨V, cV, vG, vP⟩ := Site.exists_large ((eventually_on G).and (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun j => eventually_on (P' a j)))
  obtain ⟨Q, Φ, o, d, inj, near⟩ := Matches.cells h ((cS.union cT).union cV) cT oW ((On _).pow oG) P' oP' fun a => Sum.rec (fun _ => inf_le_right)
    fun o x m => mem_left.2 fun v => by
      obtain ⟨y, k, e⟩ := mem_left.1 m v
      rw [← e, Lin.Sub.mem_pow, lineAt, Mat.of_app]; intro i; split_ifs; exacts [k, zero_mem _]
  obtain ⟨φ, unit, close⟩ := exists_scalars G Φ inj fun k => by
    simpa only [P', Sum.elim_inr, fun s => (Q s).mix_const ((o s).off_compl (On.inr ((On V).left (κ := c) ((On V).map (f := lineAt k) vG))))] using
      near (.inr k) 0 fun _ => (excess_eq_zero₂.2 (keep ((On _).map oG) le_rfl)).le
  obtain ⟨⟨A, lA, cA, oA⟩, B, lB, cB, oB⟩ := And.intro (On.exists_countable_family fun p : _ × _ => oP p.1 p.2)
    (On.exists_countable_family fun p : _ × _ => o p.1 p.2)
  obtain ⟨Y, cY, oY⟩ := exists_lies φ
  obtain ⟨g, fix, new⟩ := exists_perm_disjoint (cA.union cB) cY cT (Set.subset_compl_iff_disjoint_left.1 (Set.union_subset lA fun _ m n => lB m (.inl (.inr n))))
  refine ⟨Q, fun v => g • φ v, d, fun s => (o s).subset fun _ m n => m (.inl n), fun v =>
    ⟨(unit v).map (MulSemiringAction.toRingHom _ _ g), ((oY.apply v).image g).mono new.subset_compl_left⟩, fun j => ?_⟩
  have fixed (s) : perm g ((Q s).mix (P · j)) = (Q s).mix (P · j) := On.fixed (Partition.In.mix (fun a => On.inr (oB (s, a))) fun a => On.inl (oA (a, j))) fix
  have back (s) : (Q s).mix (P · j) = ((Q s).mix (P' · (.inl j))).map (f j) := by
    rw [← Partition.mix_map _ _ fun a => (o s).off_compl (On.inr (vP a _))]; congr! with a
    refine le_antisymm (fun x m => ?_) (Lin.Sub.map_le_iff.2 inf_le_left)
    have k : (f j).app (fun p => Function.extend (e j) (fun i => x (i, p.2)) 0 p.1) = x := by simp [f, (e j).injective.extend_apply]
    refine ⟨_, ⟨mem_comap.2 (k.symm ▸ m), mem_left.2 fun v => Lin.Sub.mem_pow.2 fun i => ?_⟩, k⟩
    classical dsimp only; rw [extend_def]; split; exacts [Lin.Sub.mem_pow.1 (le a j m) _, zero_mem _]
  have := Fintype.ofFinite (ι j)
  have comm (X : L.Sub _) : (act fun v : ι j × c => φ v.2).image (X.map (f j)) = ((act fun v : κ × c => φ v.2).image X).map (f j) := by ext; simp [f]
  change dist ((act _).image _) _ ≤ _
  rw [← fixed, ← fixed false, ← perm_act, Emb.dist_eq, back, back, comm]
  grw [dist_map_le, dist_triangle, close ((Q true).mix (P' · (.inl j))) ((Q _).mix_le_iff'.2 fun _ => inf_le_of_left_le inf_le_right), near _ δ fun a => ?_]
  · simp only [rk_pow, Nat.card_eq_fintype_card]; linarith [(exc_nonneg ..).trans (small (Q true).exists_ne_bot.choose j)]
  refine (excess_mono₃ (_root_.le_inf (Finset.sup_le fun u m => Lin.Map.image_le_iff.2 fun x k => ?_) (keep ((On _).pow oG) inf_le_right)) le_rfl).trans
    ((excess_inf_right_le ..).trans ((excess_comap_le₄ ..).trans (small a j)))
  obtain ⟨u, n, rfl⟩ := sub u m
  simpa [f] using Transport.mem_spread (ρ := fun f (v : ι j × c) => p f v.2) n (mem_comap.1 k.1)

omit [Products L] in
theorem rankAt_eq {Φ : Type*} {p : Φ → c → Op L} {S : Set Φ} {V : Finset (c → Op L)} (h : ∀ u, u ∈ V ↔ ∃ f ∈ S, p f = u) (B) :
    Transport.rankAt p S B = rankAt B (code V) := by
  rw [Transport.rankAt, ← Lin.Map.image_ofMat, Lin.Map.rk_image, rankAt]; congr 1
  · exact eq_of_forall_ge_iff fun _ => by simp only [Transport.spread_le_iff, code, mulBy_le, h, Transport.consts, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  · ext; simp [funext_iff]

section
open Variety
variable {K F : Type} [OpField K] [OpField F] [Consts K F] {e : ℕ} {μ δ : ℝ} (r : Ray K F e μ δ) {s t : Finset (ℕ × ℕ)}

theorem commute_factors (t : Finset (ℕ × ℕ)) : (t : Set (ℕ × ℕ)).Pairwise (Commute on r.V) :=
  fun _ _ _ _ n => (Set.image2_congr fun a x b y => (r.apart n a x b y).commute).trans (Set.image2_swap ..)

def part (t : Finset (ℕ × ℕ)) : Set F := t.noncommProd r.V (commute_factors r t)

theorem one_mem_part : 1 ∈ part r t :=
  noncommProd_induction _ _ _ (fun S : Set F => 1 ∈ S) (fun _ _ a b => ⟨_, a, _, b, one_mul _⟩) rfl fun _ _ => r.one_mem _

theorem finite_part : (part r t).Finite := noncommProd_induction _ _ _ Set.Finite (fun _ _ => .mul) Set.finite_one fun _ _ => r.finite _
theorem part_union (d : Disjoint s t) : part r (s ∪ t) = part r s * part r t := noncommProd_union_of_disjoint d ..
@[simp] theorem part_singleton (k) : part r {k} = r.V k := noncommProd_singleton ..

theorem part_subset : part r t ⊆ r.prod := fun _ m =>
  ⟨_, t.nodup_toList, by rwa [← t.toList_toFinset, part, noncommProd_toFinset _ _ _ t.nodup_toList] at m⟩

theorem apart_part (d : Disjoint s t) : ∀ a ∈ part r s, ∀ b ∈ part r t, a ⫫ b :=
  have k (t) (b : F) := noncommProd_induction t r.V (commute_factors r t) (fun S => ∀ a ∈ S, a ⫫ b)
    (by rintro _ _ h k _ ⟨x, m, y, n, rfl⟩; exact (h x m).mul (k y n)) (by simp)
  fun a x b y => k s b (fun i m a x => (k t a (fun j n b y => r.apart (d.symm.forall_ne_finset n m) b y a x) b y).symm) a x

end

instance : Transport.Grids := by
  refine ⟨fun k C e s q m J _ ι _ η q4 pos => ?_⟩
  classical
  have := Fintype.ofFinite J
  obtain ⟨κ, _, _, ⟨emb⟩⟩ : ∃ (κ : Type) (_ : Fintype κ), Nonempty κ ∧ Nonempty (∀ j, ι j ↪ κ) :=
    ⟨Option (Σ j, ι j), .ofFinite _, inferInstance, ⟨fun j => (Embedding.sigmaMk j).trans .some⟩⟩
  obtain ⟨e₁, big⟩ := pow_unbounded_of_one_lt (max (8 * q : ℝ) (max (2 ^ (e + 1)) (2 * C * 2 ^ (e * (m + 1))))) one_lt_two
  obtain ⟨big, e2, eC⟩ := (max_le_iff.1 big.le).imp_right max_le_iff.1
  obtain ⟨E, E1, E2⟩ := exists_ge_ge (e₁ * (s + 1)) (16 * (2 ^ e₁) ^ 3 * (s + 1))
  have κ0 : (0 : ℝ) < Fintype.card κ * (1 + 2 * Fintype.card κ * (Fintype.card κ + 1)) := by positivity
  obtain ⟨R, main⟩ := exists_matching k E (Fintype.card (Option (Fin s)) + Fintype.card (J ⊕ Option κ)) (div_pos pos κ0)
  refine ⟨R, fun {K F} _ _ _ L _ _ _ _ n μ δ p r d hard ev n0 μ0 nC δ1 few => ?_⟩
  have : NeZero n := ⟨n0.ne'⟩
  have : NeZero q := ⟨by omega⟩
  obtain ⟨M, M2, many⟩ : ∃ M > 2, n * (q * (d + 1)) ^ s < 2 ^ M := ⟨n * (q * (d + 1)) ^ s + 3, by simp, lt_trans (by simp) Nat.lt_two_pow_self⟩
  let idx (j : Fin m) (k : Factors M) := (k.1.1 + (m + 1), (finProdFinEquiv (j, k.2)).1)
  have inj {i j a b} (h : idx i a = idx j b) : i = j ∧ a = b := by
    obtain ⟨⟨l, a⟩, l', b⟩ := a, b
    obtain rfl : l = l' := Fin.ext (Nat.add_right_cancel congr($h.1))
    simpa using finProdFinEquiv.injective (Fin.ext (Prod.mk.inj h).2)
  have apart {i j} (n : i ≠ j) : Disjoint (univ.image (idx i)) (univ.image (idx j)) :=
    disjoint_iff_ne.2 (forall_mem_image.2 fun _ _ => forall_mem_image.2 fun _ _ h => n (inj h).1)
  have zero (j t) : Disjoint (image (idx j) t) {(0, 0)} := by simp [idx]
  obtain ⟨V, mem⟩ : ∃ V : Fin m → Finset (Factors M) → Finset (Fin n → Op L), ∀ j t u, u ∈ V j t ↔ ∃ f ∈ part r (t.image (idx j)), (p · f) = u :=
    ⟨fun j t => (finite_part r (t := t.image (idx j))).toFinset.image fun f v => p v f, by simp⟩
  refine ⟨fun j => part r (univ.image (idx j)), fun _ => one_mem_part r, fun i j n => apart_part r (apart n),
    fun j => by simpa using apart_part r (zero j univ), ?_, fun j => ?_⟩
  · have (l : List (Fin m)) (h : l.Nodup) : (l.map fun j => part r (univ.image (idx j))).prod = part r (l.toFinset.biUnion fun j => univ.image (idx j)) := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        rw [List.map_cons, List.prod_cons, ih h.of_cons,
          ← part_union r ((disjoint_biUnion_right ..).2 fun i m => apart (ne_of_mem_of_not_mem (List.mem_toFinset.1 m) h.notMem).symm)]; simp
    rw [List.ofFn_eq_map, this _ (List.nodup_finRange m), ← part_singleton, ← part_union r ((disjoint_biUnion_left ..).2 fun _ _ => zero ..)]; exact part_subset r
  have points : AtPoints e₁ (V j) := by
    refine ⟨fun t => (mem ..).2 ⟨1, one_mem_part r, by simp; rfl⟩, fun {t t'} d a x' b y' => ?_, fun k B size => ?_, fun t => le_trans ?_ few,
      fun t B B' h => by simpa only [rankAt_eq (mem j t)] using ev.even (finite_part r (t := t.image (idx j))) h⟩
    · obtain ⟨⟨a, x, rfl⟩, b, y, rfl⟩ := And.intro ((mem ..).1 x') ((mem ..).1 y')
      replace d := (disjoint_image (f := idx j) fun _ _ h => (inj h).2).2 d
      exact ⟨fun v w => ev.apart v w (apart_part r d a x b y), (mem ..).2 ⟨a * b, by rw [image_union, part_union r d]; exact Set.mul_mem_mul x y, by simp; rfl⟩⟩
    · obtain one | two := le_or_gt #B 1
      · obtain ⟨v, sub⟩ := card_le_one_iff_subset_singleton.1 one
        refine (mul_le_of_le_one_left (by simp) (sub_le_self _ (by positivity))).trans (rankAt_top.ge.trans (rankAt_le fun x _ =>
          mem_sup_axes one_ne_zero (mem_code ((mem ..).2 ⟨1, one_mem_part r, rfl⟩) (x v)) fun w m => by simp [mem_singleton.1 (sub m)]))
      have rich := (r.rich (l := (idx j k).1) (k := (idx j k).2) ((Fin.is_lt _).trans_le (by
        dsimp only [idx]; rw [pow_add, mul_comm]; gcongr; exact le_trans (by simp) Nat.lt_two_pow_self.le))).trans
        (ev.rich (B := B) (r.finite (idx j k)) (card_pos.1 (by omega)) (by positivity))
      rw [← part_singleton r (idx j k), ← image_singleton (idx j), rankAt_eq (mem j _)] at rich
      have a : rankAt B (code (V j {k})) / (μ / 2 ^ (e * (idx j k).1)) ≤ 1 / 2 ^ k.1.1 := by
        have C0 : 0 < C := pos_of_mul_pos_left (lt_of_lt_of_le (by simpa) nC) μ0.le
        have : (#B : ℝ) ≤ 2 * (n / (2 ^ e₁) ^ (k.1.1 + 1) : ℕ) := by norm_cast; omega
        grw [Nat.cast_div_le, nC] at this; push_cast at this
        grw [rankAt_le (C := ⊤) (by simp), rankAt_top, this, pow_succ, ← mul_le_mul (pow_le_pow_left₀ (by positivity) e2 k.1.1) eC (by positivity) (by positivity)]
        exact le_of_eq (by dsimp only [idx]; field_simp; ring)
      have b : δ / 2 ^ (idx j k).1 ≤ 1 / 2 ^ k.1.1 := by gcongr <;> simp [idx]
      rw [← le_div_iff₀ (by positivity), div_eq_mul_one_div 2]; linarith
    · rw [Transport.rankAt, rk_map_eq (by simp [funext_iff])]
      exact rk_mono (mulBy_le.2 fun u m x k => let ⟨f, m, e⟩ := (mem ..).1 m; e ▸ Transport.mem_spread (ρ := fun f v => p v f) (part_subset r m) k)
  obtain ⟨X, h⟩ := points.rayValues q4 (mod_cast big) M2 many E1 E2
  rw [← div_mul_cancel₀ η κ0.ne']
  refine Matches.pigeon emb (main hard (fun x h => congrFun (mem_of_zsmul (C := (⊥ : L.Sub Unit)) (x := fun _ => x) two_ne_zero
    (by simpa [two_zsmul, funext_iff])) ()) h le_rfl) fun u m => ?_
  obtain ⟨u, k, w, le, rfl⟩ := mem_withPowers.1 m
  obtain ⟨f, l, rfl⟩ := (mem ..).1 k
  exact ⟨(f, w), ⟨l, fun i => (le i).trans (degree_le ..)⟩, rfl⟩

end Grand.Code
