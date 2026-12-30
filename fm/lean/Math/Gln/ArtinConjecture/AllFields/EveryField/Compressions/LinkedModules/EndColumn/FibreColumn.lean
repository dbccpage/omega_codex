import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.EndColumn.FarCocycle
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.EndColumn.FlowFixesSummand
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.EndColumn.DiagonalLocus
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.EndColumn
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module Sh.RegularPoints
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n c₀ n₀ : ℕ} {S T : D.K.Lev} {O B k : Type} [CommRing O] [IsScal p O] [CommRing B] {P : Sol D.K n B}
  {i l : Fin (n + 1)} {𝔭 𝔶 : Ideal (𝒰 O D.K n)} {C : Cut n}

open Gal.GaloisCoincidences in
theorem stuck_sub {b : Gal.Frame D.K} {z : Point (Y n b S)} (dp : S.IsDeep) (l1 : S.L1) (h0 : I0 n b S ≤ z.ker) (ne : i ≠ l) {β γ} (hβ : β ∈ z.arrows i l) (hγ : γ ∈ z.arrows l i) :
    ∃ e, IsCorner (Y n b S) S (fun g (_ : Unit) => β.1 g) (fun g _ => γ.1 g) e ∧ ∀ T (h : S ≤ T), T.IsDeep → (∀ w ∈ T.primes \ S.primes, z.pt.Good w S) →
      ∀ y : Point (Y n b T), I0 n b T ≤ y.ker → y.ker ≤ (z.at h).ker → GaloisCoincidences.rk (GaloisCoincidences.std D.K i l) i l y = GaloisCoincidences.rk (GaloisCoincidences.std D.K i l) i l z →
      ∀ d ∈ (upt n b T).fib (z.f.comp (lower n b h)) S.primes, (∀ a ∈ y.ker, d.1 a = 0) → ∀ c : D.K.Prime → z.k,
      (∀ w ∉ S.primes, d.1 ((upt n b T).χ i (tau w)) - d.1 ((upt n b T).χ l (tau w)) = c w * (z.pt.χ i (frob w) - z.pt.χ l (frob w))) → ∑ w ∈ T.primes \ S.primes, c w * GaloisPointDerivations.th z.pt i l β.1 γ.1 e (frob w) = 0 := by
  obtain ⟨ρ, o⟩ := exists_opp h0 i l
  have hP := z.isPt.toIsFlagged
  have ht := (I0_le_iff.1 h0).2
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 o.char
  have key {v} (hv : v ∈ S.primes) {β} (a : GaloisCoincidences.IsLoc v (Y n b S) (z.pt.ratio i l) β) (sl : Deep v → β (tau v) = z.pt.slope b i l v * β (frob v))
      (w : Wild v ∧ up v = decide (l < i) → ∃ c, ∀ g ∈ Dec v, β g = (z.pt.ratio i l g - 1) * c) : GaloisCoincidences.pr v (Y n b S) β γ.1 = 0 :=
    (em _).elim (fun x => (w x).elim fun _ => o.localProduct_eq_zero_of_coboundary (GaloisCoincidences.isLoc hγ)) fun x => localProduct_eq_zero_of_slope dp h0 ne hγ hv x a sl
  have cβ := isCoc o.eq hβ.1 hβ.2.1 hβ.2.2.1
  have cγ := isCoc o.eq' hγ.1 hγ.2.1 hγ.2.2.1
  obtain ⟨e, he⟩ := exists_corner o.rep cβ cγ D.f1 l1 fun v hv => key hv (GaloisCoincidences.isLoc hβ) (hβ.2.2.2.1 v) fun w => ⟨_, hβ.2.2.2.2.1 v w⟩
  obtain ⟨u, hu⟩ := sum_pair_lift o.rep cβ cγ he
  refine ⟨e, he, fun T h dT good y y0 le rk d hd hy c τ => ?_⟩
  obtain ⟨β', ct, der⟩ : ∃ β' : D.K.G → z.k, IsCont (Y n b T) (X := (z.at h).k) β' ∧ GaloisCoincidences.IsDer b S.primes i l z.pt (GaloisCoincidences.std D.K i l)
      (S.primes ∪ T.primes \ S.primes : Finset _) (fun g => d.1 ((upt n b T).ratio i l g) / z.pt.ratio i l g) β.1 β' := by
    rw [Finset.union_sdiff_of_subset (primes_subset.2 h)]
    refine GaloisCoincidences.exists_der dT y0 le (z.pt_at h) (steady_std (y0.trans le)) (rk.trans (rk_at h0 h dT ..).symm) hd ⟨hd.1.1, hd.1.2.1, hy⟩ _ (fun w q => ?_) ?_
      (by rw [arrowsWith_at h0 h dT]; exact hβ)
    · refine ⟨fun x => q (x.mem T), z.isPt.η_zero w fun x => q (T.mem_primes.2 (h x.2)), fun j => ?_⟩
      rw [(isLocPt_universalPoint n b T).η_zero w fun x => q (T.mem_primes.2 x.2)]; exact GaloisCoincidences.d_zero hd.1
    · rintro g ⟨w, q, hg⟩
      exact (ratio_map _ z.f ..).trans ((congrArg z.f (ratio_unr ⟨w, fun m => q (T.prime_mem_primes.2 (h m)), hg⟩)).trans z.f.map_one)
  obtain ⟨h1, h2, h3, h4⟩ := GaloisPointDerivations.dlog_ratio h0 h hd i l _ fun _ => rfl
  have E := (hu (T.primes \ S.primes) _ (fun g _ => β' g) (fun w m => ⟨(good w m).1, by
      simpa [o.eq, GPt.ratio, GaloisPointDerivations.χ_inv hP ht, sub_eq_zero, mul_inv_eq_one₀ (GaloisPointDerivations.χ_ne hP ht _ _)] using (good w m).2.ne ne⟩) h1 h2 h3
    ⟨fun g g' => by ext ⟨⟩; simp [Matrix.mulVec, dotProduct, o.eq, der.mul], .pi fun _ => cont_down h ct,
      fun g hg => ⟨funext fun _ => (der.unr g hg).1, (der.unr g hg).2⟩⟩).symm.trans (Finset.sum_eq_zero fun v hv =>
    key hv ⟨cont_down h ct, fun g hg g' => by simp only [der.mul, der.old v hv g hg, zero_mul, add_zero]⟩ (der.deep v hv) (der.wild v))
  refine .trans (Finset.sum_congr rfl fun w m => ?_) ((smul_eq_zero_iff_eq u).1 E)
  have g := good w m
  have := sub_ne_zero.2 (g.2.ne ne)
  have := GaloisPointDerivations.χ_ne hP ht l (frob w)
  simp only [h4, GaloisPointDerivations.χ_unr hP (Gal.Det.tau_off g.1.deep g.1.notMem), div_one, τ w g.1.notMem]
  simp [Gal.theta, GaloisPointDerivations.th, Matrix.mulVec, o.eq, GPt.ratio, GaloisPointDerivations.χ_inv hP ht, GaloisPointDerivations.Coc.inv hP ht hγ.1]
  field

open Gal.Det in
theorem far_vector [IsCNL B] [IsDomain B] [Algebra O B] [Field k] [CharP k p] [Algebra B k] [IsFractionRing B k] (le : c₀ + n₀ ≤ n) (en : IsEnd c₀ n₀ l) (ne : i ≠ l)
    (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f] (eP : (uS O D.K n).map f = P) (hP : IsSol S P) (t : P.t = 0) (pP : ∀ x : D.K.G, ↑x ∈ EisensteinLadder.pKer S → P.x x = 1) {Q}
    (eQ : (gp P).map (algebraMap B k) = Q) (sep : ∀ v : D.K.Prime, v.place ∈ A.set → Function.Injective fun i => Q.χ i (frob v))
    (ind : ∀ v : D.K.Prime, v.place ∈ A.set → Pairwise fun a b : Fin (n + 1) → ℕ => ∃ g ∈ Dec v, ∏ j, Q.χ j g ^ a j ≠ ∏ j, Q.χ j g ^ b j) {θ} (hθ : IsCls S B θ) (pθ : ProP S θ)
    (no : ∀ X : D.K.G →* MatrixVectorAlgebra n k, (∀ g, (Q.x g).y = (X g).y) → (∃ g : D.K.ε.ker, Function.Injective fun a : Fin (n + 1) → ℕ => ∏ j, ch j (X g) ^ a j) → Alien le i l X θ) :
    ∀ᶠ T in far A, S ≤ T → ∃ d ∈ Tan f (sols O n T), (∀ a, d (subMap O D.K n c₀ n₀ a) = 0) ∧ (∀ a, d (toLoc O D.K n a) = 0) ∧
      (∀ v ∈ S.primes, ∀ i, d ((gp (uS O D.K n)).η v i) = 0 ∧ ∀ g ∈ Dec v, d ((gp (uS O D.K n)).χ i g) = 0) ∧ ∃ c : D.K.Prime → k,
      (∀ w ∉ S.primes, algebraMap B k (d ((gp (uS O D.K n)).χ i (tau w))) - algebraMap B k (d ((gp (uS O D.K n)).χ l (tau w))) = c w * (Q.χ i (frob w) - Q.χ l (frob w))) ∧
      ∑ w ∈ T.primes \ S.primes, c w * θ (frob w) ≠ 0 := by
  obtain ⟨X, cx, el, one⟩ := Sh.RegularPoints.exists_rep hP t
  obtain ⟨ι, hι⟩ := exists_lgMap (n := n) (B := B) (k := k)
  obtain ⟨X', hX⟩ : ∃ X' : D.K.G →* MatrixVectorAlgebra n k, ⇑X' = fun g => ι (X g) := ⟨.comp ι X, rfl⟩
  have ey (g) : (Q.x g).y = (X' g).y := by simp [← eQ, gp, ← el, hX, hι]
  have eχ (j g) : ch j (X' g) = Q.χ j g := (congrFun₂ (ey g) j j).symm
  have cx' : IsCont B X' := hX ▸ cx.map ι.toLinearMap
  have unr (g) (m : g ∈ inertiaOff D.K.G S.set) : X' g = 1 := by simp [hX, one g (hP.unr g m)]
  filter_upwards [far_isLevel, far_ideal le en ne cx' unr (fun x m g => by simp [hX, one x (pP x m)]) hθ pθ
    (no X' ey (EndColumn.exists_indep (A := A) cx' unr (by simpa only [eχ] using ind)))] with T lev h ST
  obtain ⟨H₀, _, _, fl, H0, M0, c, τ, sum⟩ := h ST
  simp only [hX, hι] at fl
  obtain ⟨u, ne, H, M, η, fl, eM, eH⟩ := flow_clear fl
  have z {a : MatrixVectorAlgebra n B} {b : MatrixVectorAlgebra n k} (e : a.map (algebraMap B k) = u • b) (h : cut le b = 0) : cut le a = 0 := by
    rw [cut_eq_zero] at h ⊢
    exact ⟨fun i l => by simpa [h] using congrArg (·.y (sh c₀ i) (sh c₀ l)) e, fun j => by simpa [h] using congrArg (·.u (Summands₂.ed le j)) e⟩
  obtain ⟨d, hd, sub, loc, dx, dη⟩ := flow_tan f eP hP t ST cx el (fun g m => one g (hP.unr g m)) fl le (fun g => z (eH g) (H0 g)) (fun v m => z (eM v m) (M0 v))
    fun v m _ _ e => sep v ((lev.1.mem _ (T.mem_primes.1 m)).resolve_left v.2) (by subst eQ; exact congrArg (algebraMap B k) e)
  refine ⟨d, hd, sub, loc, fun v m i => ⟨?_, fun g hg => (dx g i).trans ?_⟩, fun w => algebraMap B k u * c w, fun w m => ?_, ?_⟩
  · by_cases w : Wild v <;> simp [gp, w, dη, fl.zero v (by simp [m])]
  · simp [fl.old v m g hg, Gal.Det.triangularAlgebraMul_zero_apply_diag, mul_comm]
  · have e (i) : algebraMap B k (d ((gp (uS O D.K n)).χ i (tau w))) = u • ch i (H₀ (tau w)) := (congrArg _ (dx _ i)).trans (congrArg (·.y i i) (eH (tau w)))
    rw [e, e, ← smul_sub, τ w m, eχ, eχ, Algebra.smul_def, mul_assoc]
  · simpa [mul_assoc, ← Finset.mul_sum, sum] using ne

theorem model_indep (M : Model S 𝔭) (h : IsBase A 𝔶) (le : 𝔭 ≤ 𝔶) (v : D.K.Prime) (m : v.place ∈ A.set) :
    Pairwise fun a b : Fin (n + 1) → ℕ => ∃ g ∈ Dec v, ∏ j, M.Q.χ j g ^ a j ≠ ∏ j, M.Q.χ j g ^ b j := fun _ _ ne =>
  (h.indep v m ne).imp fun _ k => ⟨k.1, fun e => k.2 (le (M.eq_iff.1 (by simp only [map_prod, map_pow]; exact e)))⟩

open Model (Q) in
theorem far_drop (M : Model S 𝔭) (h : IsBase A 𝔶) (le : 𝔭 ≤ 𝔶) (en : IsEnd C.c C.k l) (dp : S.IsDeep) (l1 : S.L1) (lt : i ≠ l) {β γ} (hβ : β ∈ M.z.arrows i l) (hγ : γ ∈ M.z.arrows l i)
    (nβ : β.1 ∉ GaloisPointDerivations.own M.Q i l) (nγ : γ.1 ∉ GaloisPointDerivations.own M.Q l i) (𝔠) : ∀ᶠ T in far A, S ≤ T → ∀ 𝔮 ≤ 𝔭,
      𝔮 = sat (fibre T 𝔶 𝔠 C) 𝔶 → ∀ N : Model T 𝔮, GaloisCoincidences.rk (GaloisCoincidences.std D.K i l) i l N.z ≠ GaloisCoincidences.rk (GaloisCoincidences.std D.K i l) i l M.z := by
  have := (IsFractionRing.injective M.B M.z.k).isDomain _
  obtain ⟨e, he, stuck⟩ := stuck_sub dp l1 M.zero lt hβ hγ
  have hP := M.z.isPt.toIsFlagged
  have ht := (I0_le_iff.1 M.zero).2
  have pP (x) := M.sol.pKer (g := x) (M.char ▸ zero_mem _) (small M.f)
  have pχ (j) : ProP S (M.z.pt.χ j) := fun x m g => by
    simp only [M.χ_eq, Q, GPt.χ_map]; simp only [GPt.χ, gp, M.sol.rep.mul, pP x m, groupMul_one]
  have pA {i l β} (hβ : β ∈ M.z.arrows i l) : ProP S β.1 := proP_of_diff hβ.2.1 (fun x g => M.z.pt.ratio i l g * β.1 x) hβ.1
    (fun x m => by simp [hβ.2.2.1 x m]) fun _ x m g => by simp only [GPt.ratio, pχ i x m g, (pχ l).inv x m g]
  have coc {i l β} (hβ : β ∈ M.z.arrows i l) : GaloisPointDerivations.Coc M.Q i l β.1 := by simpa only [GaloisPointDerivations.Coc, GPt.ratio, M.χ_eq] using hβ.1
  have ce (g h) : e (g * h) = e g + e h + γ.1 g⁻¹ * β.1 h := by simp [he.mul]
  have pe : ProP S e := proP_of_diff he.cont (fun x g => e x + γ.1 g⁻¹ * β.1 x) (by simp [ce, add_assoc])
    (fun x m => by simp [he.unr x m, hβ.2.2.1 x m]) fun _ x m g => by simp only [(pA hγ).inv x m g]
  have cls : Gal.Det.IsCls S M.B (GaloisPointDerivations.th M.z.pt i l β.1 γ.1 e) :=
    ⟨M.cont ((((hP.cont_y i i).sub (hP.cont_y l l)).mul he.cont).add (((hP.cont_y i i).mul hγ.2.1).mul hβ.2.1)),
      fun g h => by obtain ⟨_, _, q⟩ := GaloisPointDerivations.th_mul hP ht hβ.1 hγ.1 ce; simp only [q]; ring,
      fun g h m => by simp [GaloisPointDerivations.th, hβ.1 g h, hγ.1 g h, ce, GaloisPointDerivations.χ_mul hP ht, GaloisPointDerivations.χ_unr hP m, hβ.2.2.1 h m, hγ.2.2.1 h m, he.unr h m]⟩
  have mul : IsMul M.Q := ⟨by simp only [Q, GPt.map_x, gp, M.sol.rep.one]; ext <;> simp [Matrix.one_apply], fun _ _ => by simp only [Q, GPt.map, gp, M.sol.rep.mul, map_groupMul]⟩
  have no (X ey ind) := alien (Summands₂.cut_le C) (X := X) en lt mul (funext fun j => (congrArg (algebraMap M.B M.z.k) (congrFun M.t j)).trans (map_zero _)) (M.spans h le) ey ind
    (coc hβ) (coc hγ) ce nβ nγ
  rw [show GaloisPointDerivations.th M.Q i l β.1 γ.1 e = GaloisPointDerivations.th M.z.pt i l β.1 γ.1 e by ext; simp only [GaloisPointDerivations.th, M.χ_eq]] at no
  have sep (v : D.K.Prime) (m : v.place ∈ A.set) : Function.Injective fun i => M.Q.χ i (frob v) :=
    fun _ _ e => by_contra fun ne => h.sep m ne (le (M.eq_iff.1 e))
  filter_upwards [far_isLevel, far_vector (Summands₂.cut_le C) en lt (Q := M.Q) M.f rfl M.sol M.t pP rfl sep (model_indep M h le) cls
    (fun x m g => by simp only [GaloisPointDerivations.th, pχ _ x m g, pe x m g, pA hβ x m g, pA hγ x m g]) no] with T lev H ST 𝔮 le' eq N rk
  obtain ⟨d, hd, sub, loc, old, c, new, ne⟩ := H ST
  obtain ⟨δ, hδ, E⟩ := M.exists_der N ST le' (d := d) (by
    subst eq
    have ge : sat (fibre T 𝔶 𝔠 C) 𝔶 ≤ RingHom.ker M.f := fun a z => (M.ker a).2 (le' z)
    have k := ArtinAllFieldsProofs.DualNumberSmoothLocus.kills_all (𝔠 := 𝔠.diag) (S := T) hd (fun _ m => ge (le_sat h.prime (Ideal.mem_sup_left m))) hd.2 fun a _ => loc a
    exact tan_fibre C h.prime (fun a z => le ((M.ker a).1 z)) ge ⟨hd.1, fun a m => (ArtinAllFieldsProofs.DualNumberSmoothLocus.snd_dualHom hd a).symm.trans (congrArg TrivSqZeroExt.snd (k m))⟩ sub)
  refine ne (stuck T ST lev.2 (fun w m => ?_) N.z N.zero (M.exists_map N ST le').1 rk (δ, 0)
    ⟨⟨hδ.1, hδ.2.1, Set.forall_mem_range.2 fun j => hδ.2.2 _ (N.zero (GaloisCoincidences.t_mem j))⟩, fun _ _ => zero_mem _, fun _ _ _ => rfl, fun v m j => ?_, fun v m g hg j k => ?_⟩
    hδ.2.2 c fun w m => (congrArg₂ (· - ·) (E (N.φ_χ i _)) (E (N.φ_χ l _))).trans (by rw [M.χ_eq]; exact new w m))
  · rw [Finset.mem_sdiff] at m
    have a := (lev.1.mem _ (T.mem_primes.1 m.1)).resolve_left fun h => m.2 (Wild.mem h S)
    exact ⟨fresh_of_mem a m.2, M.χ_eq ▸ sep w a⟩
  · exact (E (a := (gp (uS O D.K n)).η v j) (congrArg (·.η v j) N.pt)).trans (by rw [(old v m j).1, map_zero])
  · have := congrArg (fun P => (P.loc v g).y j k) N.pt
    simp only [GPt.loc_map, diagonalPoint_loc, El.map_y, Matrix.map_apply] at this
    refine (E this).trans ?_
    by_cases e : j = k <;> simp [dg, e, algebraCommutator, (old v (m.elim (·.mem S) id) k).2 g hg]

theorem far_corank (h : IsBase A 𝔶) (en : IsEnd C.c C.k l) {𝔠} {𝔭 : D.K.Lev → Ideal (𝒰 O D.K n)} (eq : ∀ S, 𝔭 S = sat (fibre S 𝔶 𝔠 C) 𝔶)
    (gen : ∀ᶠ S in far A, 𝔭 S ≤ 𝔶 ∧ Nonempty (Model S (𝔭 S))) (ne : i ≠ l) :
    ∀ᶠ S in far A, ∀ M : Model S (𝔭 S), (∀ v, Wild v → ∃ g ∈ Dec v, M.Q.χ i g ≠ M.Q.χ l g) → M.z.corank i l ≤ GaloisCoincidences.adj i l := by
  obtain ⟨s, ev, H⟩ := (gen.and far_isLevel).exists_mem
  have anti {S T} (l : S ≤ T) : 𝔭 T ≤ 𝔭 S := by rw [eq, eq]; exact sat_mono (sup_le_sup_right (sup_le_sup_right (sols_anti l) _) _) le_rfl
  obtain ⟨⟨S₀, M₀⟩, m₀, min⟩ := (measure fun x : Σ S, Model S (𝔭 S) => GaloisCoincidences.rk (GaloisCoincidences.std D.K i l) i l x.2.z).wf.has_min {x | x.1 ∈ s}
    ((Filter.nonempty_of_mem ev).elim fun S m => ⟨⟨S, (H S m).1.2.some⟩, m⟩)
  filter_upwards [ev, far_ge (H S₀ m₀).2.1, far_L1] with S m ge l1 M free
  by_contra no
  obtain ⟨β, hβ, nβ⟩ := not_forall₂.1 fun o => no (M.corank_le o fun v w _ => free v w)
  rw [corank_symm M.zero (H S m).2.2, GaloisCoincidences.adj_comm] at no
  obtain ⟨γ, hγ, nγ⟩ := not_forall₂.1 fun o => no (M.corank_le o fun v w _ => (free v w).imp fun _ => And.imp_right Ne.symm)
  obtain ⟨T, drop, ST, m'⟩ := ((far_drop M h (H S m).1.1 en (H S m).2.2 l1 ne hβ hγ nβ nγ 𝔠).and ((far_ge (H S m).2.1).and ev)).exists
  obtain ⟨N⟩ := (H T m').1.2
  have a := (rk_mono M.zero (M₀.exists_map M ge (anti ge)).1 _).trans_eq (GaloisCoincidences.rk_at M₀.zero ge (H S m).2.2 (GaloisCoincidences.std D.K i l) i l)
  have c := (rk_mono N.zero (M.exists_map N ST (anti ST)).1 _).trans_eq (GaloisCoincidences.rk_at M.zero ST (H T m').2.2 (GaloisCoincidences.std D.K i l) i l)
  exact min ⟨T, N⟩ m' ((c.lt_of_ne (drop ST _ (anti ST) (eq T) N)).trans_le a)

end ArtinAllFields.EF.Rat.LinkedModules.EndColumn
