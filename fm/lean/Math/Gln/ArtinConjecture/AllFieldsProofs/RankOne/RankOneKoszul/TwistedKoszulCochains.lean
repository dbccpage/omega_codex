import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.WangSequence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.RankOneKoszulBockstein
open ArtinAllFields.Zeta.RankOneChains.Wang

variable {I R : Type} [CommRing R]

theorem δ_def (f : List I → R) (s : List I) : δ f s = ArtinSoluble.Z.K.cob f s := rfl

theorem δ_mul (c : R) (f : List I → R) (s : List I) : δ (fun t => c * f t) s = c * δ f s :=
  (map_cob (AddMonoidHom.mulLeft c) f s).symm

theorem δ_add (f g : List I → R) (s : List I) : δ (fun t => f t + g t) s = δ f s + δ g s := by
  have := map_add (δ (I := I) (W := R)) f g
  exact congrFun this s

def cupZeroCochain₂ (F : I → R) (g : List I → R) : List I → R
  | [] => 0
  | v :: s => F v * g (v :: s)

def cupOneCochain (F : I → I → R) (g : List I → R) : List I → R
  | [] => 0
  | [_] => 0
  | v :: w :: s => F v w * g (w :: s)

theorem coboundary_cupZeroCochain (F : I → R) (g : List I → R) (g0 : g [] = 0) :
    δ (cupZeroCochain₂ F g) = fun s => cupOneCochain (fun v w => F w - F v) g s + cupZeroCochain₂ F (δ g) s := by
  funext s
  cases s with
  | nil => simp [cupZeroCochain₂, cupOneCochain]
  | cons x s =>
    rw [δ_cons]
    have e : (fun t => cupZeroCochain₂ F g (x :: t)) = fun t => F x * g (x :: t) := rfl
    rw [e, δ_mul]
    cases s with
    | nil => simp [cupZeroCochain₂, cupOneCochain, δ_cons, g0]
    | cons y s => simp only [cupZeroCochain₂, cupOneCochain, δ_cons]; ring

theorem coboundary_cupOneCochain (F : I → I → R) (g : List I → R) (g0 : g [] = 0) (hF : ∀ u v w, F v w - F u w + F u v = 0) :
    δ (cupOneCochain F g) = fun s => -cupOneCochain F (δ g) s := by
  funext s
  match s with
  | [] => simp [cupOneCochain]
  | [x] => simp [cupOneCochain, δ_cons]
  | x :: y :: s2 =>
    rw [δ_cons, δ_cons]
    have e : (fun t => cupOneCochain F g (x :: y :: t)) = fun t => F x y * g (y :: t) := rfl
    rw [e, δ_mul]
    match s2 with
    | [] => simp [cupOneCochain, δ_cons, g0]
    | z :: s3 =>
      simp only [cupOneCochain, δ_cons]
      have := hF x y z
      linear_combination g (z :: s3) * this

theorem cupOneCochain_congr_left {F F' : I → I → R} (h : ∀ v w, F v w = F' v w) (g : List I → R) : cupOneCochain F g = cupOneCochain F' g := by
  funext s; match s with
  | [] => rfl
  | [_] => rfl
  | v :: w :: s => simp [cupOneCochain, h]

theorem cupOneCochain_mul_right (F : I → I → R) (c : R) (g : List I → R) (s : List I) : cupOneCochain F (fun t => c * g t) s = c * cupOneCochain F g s := by
  match s with
  | [] => simp [cupOneCochain]
  | [_] => simp [cupOneCochain]
  | v :: w :: s => simp only [cupOneCochain]; ring

theorem cupOneCochain_mul_left (F : I → I → R) (c : R) (g : List I → R) (s : List I) : cupOneCochain (fun v w => c * F v w) g s = c * cupOneCochain F g s := by
  match s with
  | [] => simp [cupOneCochain]
  | [_] => simp [cupOneCochain]
  | v :: w :: s => simp only [cupOneCochain]; ring

theorem cupZeroCochain_mul_right (F : I → R) (c : R) (g : List I → R) (s : List I) : cupZeroCochain₂ F (fun t => c * g t) s = c * cupZeroCochain₂ F g s := by
  cases s with
  | nil => simp [cupZeroCochain₂]
  | cons v s => simp only [cupZeroCochain₂]; ring

theorem cupOneCochain_sum {β : Type} (F : I → I → R) (B : Finset β) (g : β → List I → R) (s : List I) :
    cupOneCochain F (fun t => ∑ b ∈ B, g b t) s = ∑ b ∈ B, cupOneCochain F (g b) s := by
  match s with
  | [] => simp [cupOneCochain]
  | [_] => simp [cupOneCochain]
  | v :: w :: s => simp only [cupOneCochain, Finset.mul_sum]

theorem cupZeroCochain_sum {β : Type} (F : I → R) (B : Finset β) (g : β → List I → R) (s : List I) :
    cupZeroCochain₂ F (fun t => ∑ b ∈ B, g b t) s = ∑ b ∈ B, cupZeroCochain₂ F (g b) s := by
  cases s with
  | nil => simp [cupZeroCochain₂]
  | cons v s => simp only [cupZeroCochain₂, Finset.mul_sum]

variable {ι : Type} [LinearOrder ι]

def K (k0 : ι → I → R) (k1 : ι → I → I → R) : List ι → Finset ι → List I → R
  | [], _ => fun s => if s.length = 1 then 1 else 0
  | a :: L, J => if a ∈ J then cupOneCochain (k1 a) (K k0 k1 L J) else cupZeroCochain₂ (k0 a) (K k0 k1 L J)

variable (k0 : ι → I → R) (k1 : ι → I → I → R)

theorem K_nil_eq : ∀ (L : List ι) (J : Finset ι), K k0 k1 L J [] = 0
  | [], J => by simp [K]
  | a :: L, J => by by_cases h : a ∈ J <;> simp [K, h, cupZeroCochain₂, cupOneCochain]

theorem K_congr : ∀ (L : List ι) (J J' : Finset ι), (∀ a ∈ L, a ∈ J ↔ a ∈ J') → K k0 k1 L J = K k0 k1 L J'
  | [], J, J', _ => rfl
  | a :: L, J, J', h => by
    have ih := K_congr L J J' fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha := h a (List.mem_cons_self ..)
    by_cases m : a ∈ J
    · simp [K, m, ha.1 m, ih]
    · simp [K, m, (not_congr ha).1 m, ih]

theorem δ_base : δ (fun s : List I => if s.length = 1 then (1 : R) else 0) = 0 := by
  funext s
  cases s with
  | nil => rfl
  | cons x s =>
    rw [δ_cons]
    cases s with
    | nil => simp
    | cons y s =>
      rw [δ_cons]
      have : (fun t : List I => if (x :: y :: t).length = 1 then (1 : R) else 0) = 0 := by funext t; simp
      rw [this, map_zero]
      simp

theorem δ_K (x : ι → R) (hδ0 : ∀ a v w, k0 a w - k0 a v = (x a - 1) * k1 a v w)
    (hcoc : ∀ a u v w, k1 a v w - k1 a u w + k1 a u v = 0) :
    ∀ (L : List ι), L.Pairwise (· > ·) → ∀ (J : Finset ι) (s : List I), δ (K k0 k1 L J) s =
      ∑ b ∈ L.toFinset \ J, (-1 : R) ^ (J.filter (fun c => c ∈ L ∧ b < c)).card * ((x b - 1) * K k0 k1 L (insert b J) s)
  | [], _, J, s => by simp [K, δ_base]
  | a :: L, hs, J, s => by
    obtain ⟨hlt, hs⟩ := List.pairwise_cons.1 hs
    have aL : a ∉ L := fun m => lt_irrefl a (hlt a m)
    have ih := δ_K x hδ0 hcoc L hs
    by_cases ha : a ∈ J
    · have e1 : K k0 k1 (a :: L) J = cupOneCochain (k1 a) (K k0 k1 L J) := by simp [K, ha]
      rw [e1, coboundary_cupOneCochain _ _ (K_nil_eq k0 k1 L J) (hcoc a)]
      simp only
      rw [show δ (K k0 k1 L J) = fun t => ∑ b ∈ L.toFinset \ J, (-1 : R) ^ (J.filter (fun c => c ∈ L ∧ b < c)).card *
          ((x b - 1) * K k0 k1 L (insert b J) t) from funext fun t => ih J t, cupOneCochain_sum, ← Finset.sum_neg_distrib]
      have eF : (a :: L).toFinset \ J = L.toFinset \ J := by
        ext b; simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨rfl | m, n⟩; exacts [absurd ha n, ⟨m, n⟩]
        · rintro ⟨m, n⟩; exact ⟨Or.inr m, n⟩
      rw [eF]
      refine Finset.sum_congr rfl fun b hb => ?_
      obtain ⟨bL, bJ⟩ := Finset.mem_sdiff.1 hb
      rw [List.mem_toFinset] at bL
      have e2 : K k0 k1 (a :: L) (insert b J) = cupOneCochain (k1 a) (K k0 k1 L (insert b J)) := by simp [K, ha]
      have hc : (J.filter (fun c => c ∈ a :: L ∧ b < c)).card = (J.filter (fun c => c ∈ L ∧ b < c)).card + 1 := by
        have : J.filter (fun c => c ∈ a :: L ∧ b < c) = insert a (J.filter (fun c => c ∈ L ∧ b < c)) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_insert, List.mem_cons]
          constructor
          · rintro ⟨m, rfl | m', lt⟩; exacts [Or.inl rfl, Or.inr ⟨m, m', lt⟩]
          · rintro (rfl | ⟨m, m', lt⟩); exacts [⟨ha, Or.inl rfl, hlt b bL⟩, ⟨m, Or.inr m', lt⟩]
        rw [this, Finset.card_insert_of_notMem (by simp [aL])]
      rw [e2, hc, cupOneCochain_mul_right, cupOneCochain_mul_right, pow_succ]; ring
    · have e1 : K k0 k1 (a :: L) J = cupZeroCochain₂ (k0 a) (K k0 k1 L J) := by simp [K, ha]
      rw [e1, coboundary_cupZeroCochain _ _ (K_nil_eq k0 k1 L J)]
      simp only
      rw [show δ (K k0 k1 L J) = fun t => ∑ b ∈ L.toFinset \ J, (-1 : R) ^ (J.filter (fun c => c ∈ L ∧ b < c)).card *
          ((x b - 1) * K k0 k1 L (insert b J) t) from funext fun t => ih J t, cupZeroCochain_sum]
      have eF : (a :: L).toFinset \ J = insert a (L.toFinset \ J) := by
        ext b; simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | m, n⟩; exacts [Or.inl rfl, Or.inr ⟨m, n⟩]
        · rintro (rfl | ⟨m, n⟩); exacts [⟨Or.inl rfl, ha⟩, ⟨Or.inr m, n⟩]
      rw [eF, Finset.sum_insert (by simp [aL])]
      congr 1
      · have h0 : (J.filter (fun c => c ∈ a :: L ∧ a < c)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro c _ ⟨m, lt⟩
          rcases List.mem_cons.1 m with e | m
          · subst e; exact lt_irrefl _ lt
          · exact lt_asymm lt (hlt c m)
        have e2 : K k0 k1 (a :: L) (insert a J) = cupOneCochain (k1 a) (K k0 k1 L J) := by
          simp only [K, Finset.mem_insert_self, if_true]
          rw [K_congr k0 k1 L (insert a J) J fun c hc => by simp [Finset.mem_insert, show c ≠ a from fun e => aL (e ▸ hc)]]
        rw [h0, pow_zero, one_mul, e2, cupOneCochain_congr_left (fun v w => hδ0 a v w), cupOneCochain_mul_left]
      · refine Finset.sum_congr rfl fun b hb => ?_
        obtain ⟨bL, bJ⟩ := Finset.mem_sdiff.1 hb
        rw [List.mem_toFinset] at bL
        have ne : a ≠ b := fun e => aL (e ▸ bL)
        have e2 : K k0 k1 (a :: L) (insert b J) = cupZeroCochain₂ (k0 a) (K k0 k1 L (insert b J)) := by simp [K, ha, ne]
        have hc : J.filter (fun c => c ∈ a :: L ∧ b < c) = J.filter (fun c => c ∈ L ∧ b < c) := by
          ext c; simp only [Finset.mem_filter, List.mem_cons]
          constructor
          · rintro ⟨m, rfl | m', lt⟩; exacts [absurd m ha, ⟨m, m', lt⟩]
          · rintro ⟨m, m', lt⟩; exact ⟨m, Or.inr m', lt⟩
        rw [e2, hc, cupZeroCochain_mul_right, cupZeroCochain_mul_right]

theorem K_map {U : Type} (act : U → I → I) (ch : ι → U → R) (h0 : ∀ a u v, k0 a (act u v) * ch a u = k0 a v)
    (h1 : ∀ a u v w, k1 a (act u v) (act u w) * ch a u = k1 a v w) (u : U) :
    ∀ (L : List ι) (J : Finset ι) (s : List I), K k0 k1 L J (s.map (act u)) * (L.map fun a => ch a u).prod = K k0 k1 L J s
  | [], J, s => by simp [K]
  | a :: L, J, s => by
    have ih := K_map act ch h0 h1 u L J
    rw [List.map_cons, List.prod_cons]
    by_cases ha : a ∈ J
    · simp only [K, ha, if_true]
      match s with
      | [] => simp [cupOneCochain]
      | [_] => simp [cupOneCochain]
      | v :: w :: s =>
        simp only [List.map_cons, cupOneCochain]
        have := ih (w :: s); have := h1 a u v w
        simp only [List.map_cons] at *
        calc k1 a (act u v) (act u w) * K k0 k1 L J (act u w :: List.map (act u) s) * (ch a u * (List.map (fun a => ch a u) L).prod)
            = (k1 a (act u v) (act u w) * ch a u) * (K k0 k1 L J (act u w :: List.map (act u) s) * (List.map (fun a => ch a u) L).prod) := by ring
          _ = _ := by rw [‹k1 a (act u v) (act u w) * ch a u = k1 a v w›, ‹K k0 k1 L J (act u w :: List.map (act u) s) * _ = _›]
    · simp only [K, ha, if_false]
      match s with
      | [] => simp [cupZeroCochain₂]
      | v :: s =>
        simp only [List.map_cons, cupZeroCochain₂]
        have e1 := ih (v :: s); have e2 := h0 a u v
        simp only [List.map_cons] at e1
        calc k0 a (act u v) * K k0 k1 L J (act u v :: List.map (act u) s) * (ch a u * (List.map (fun a => ch a u) L).prod)
            = (k0 a (act u v) * ch a u) * (K k0 k1 L J (act u v :: List.map (act u) s) * (List.map (fun a => ch a u) L).prod) := by ring
          _ = _ := by rw [e2, e1]

theorem K_ringHom {R' : Type} [CommRing R'] (φ : R →+* R') :
    ∀ (L : List ι) (J : Finset ι) (s : List I), φ (K k0 k1 L J s) = K (fun a v => φ (k0 a v)) (fun a v w => φ (k1 a v w)) L J s
  | [], J, s => by simp only [K]; split_ifs <;> simp
  | a :: L, J, s => by
    have ih := K_ringHom φ L J
    by_cases ha : a ∈ J
    · simp only [K, ha, if_true]
      match s with
      | [] => simp [cupOneCochain]
      | [_] => simp [cupOneCochain]
      | v :: w :: s => simp [cupOneCochain, ih]
    · simp only [K, ha, if_false]
      match s with
      | [] => simp [cupZeroCochain₂]
      | v :: s => simp [cupZeroCochain₂, ih]

theorem K_len : ∀ (L : List ι) (J : Finset ι) (s : List I), s.length ≠ (L.filter (· ∈ J)).length + 1 → K k0 k1 L J s = 0
  | [], J, s, h => by simp only [List.filter_nil, List.length_nil, zero_add] at h; simp [K, h]
  | a :: L, J, s, h => by
    have ih := K_len L J
    by_cases ha : a ∈ J
    · simp only [K, ha, if_true]
      simp [ha] at h
      match s with
      | [] => simp [cupOneCochain]
      | [_] => simp [cupOneCochain]
      | v :: w :: s => simp only [cupOneCochain]; rw [ih (w :: s) (by simp at h ⊢; omega), mul_zero]
    · simp only [K, ha, if_false]
      simp [ha] at h
      match s with
      | [] => simp [cupZeroCochain₂]
      | v :: s => simp only [cupZeroCochain₂]; rw [ih (v :: s) (by simpa using h), mul_zero]

end ArtinAllFieldsProofs.RankOneKoszulBockstein
