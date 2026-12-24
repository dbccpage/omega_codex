use num_bigint::BigInt;

// The existing v3 receipts were scheduled by CPython's integer-seeded MT19937.
// Preserve its seed-key mixing, rejection sampling, and 32-bit word order.
const WORDS: usize = 624;

pub(crate) struct RecordedRandom {
    words: [u32; WORDS],
    cursor: usize,
}

impl RecordedRandom {
    pub(crate) fn from_integer(seed: &BigInt) -> Self {
        let mut key = seed.magnitude().to_u32_digits();
        if key.is_empty() {
            key.push(0);
        }
        let mut words = [0u32; WORDS];
        words[0] = 19_650_218;
        for at in 1..WORDS {
            let previous = words[at - 1];
            words[at] = 1_812_433_253u32
                .wrapping_mul(previous ^ (previous >> 30))
                .wrapping_add(at as u32);
        }
        let mut at = 1;
        for step in 0..WORDS.max(key.len()) {
            let previous = words[at - 1];
            let word = step % key.len();
            words[at] = (words[at] ^ (previous ^ (previous >> 30)).wrapping_mul(1_664_525))
                .wrapping_add(key[word])
                .wrapping_add(word as u32);
            at = advance_key(&mut words, at);
        }
        for _ in 0..WORDS - 1 {
            let previous = words[at - 1];
            words[at] = (words[at] ^ (previous ^ (previous >> 30)).wrapping_mul(1_566_083_941))
                .wrapping_sub(at as u32);
            at = advance_key(&mut words, at);
        }
        words[0] = 0x8000_0000;
        Self {
            words,
            cursor: WORDS,
        }
    }

    fn next(&mut self) -> u32 {
        if self.cursor == WORDS {
            for at in 0..WORDS {
                let mixed =
                    (self.words[at] & 0x8000_0000) | (self.words[(at + 1) % WORDS] & 0x7fff_ffff);
                let parity = if mixed & 1 == 0 { 0 } else { 0x9908_b0df };
                self.words[at] = self.words[(at + 397) % WORDS] ^ (mixed >> 1) ^ parity;
            }
            self.cursor = 0;
        }
        let mut word = self.words[self.cursor];
        self.cursor += 1;
        word ^= word >> 11;
        word ^= (word << 7) & 0x9d2c_5680;
        word ^= (word << 15) & 0xefc6_0000;
        word ^ (word >> 18)
    }

    pub(crate) fn unit_float(&mut self) -> f64 {
        let high = u64::from(self.next() >> 5);
        let low = u64::from(self.next() >> 6);
        ((high << 26) | low) as f64 / 9_007_199_254_740_992.0
    }

    pub(crate) fn below(&mut self, limit: u32) -> u32 {
        assert!(limit > 0, "random range must be nonempty");
        let bits = u32::BITS - limit.leading_zeros();
        loop {
            let candidate = self.next() >> (u32::BITS - bits);
            if candidate < limit {
                return candidate;
            }
        }
    }

    pub(crate) fn bits128(&mut self) -> u128 {
        [0, 32, 64, 96]
            .into_iter()
            .fold(0, |value, shift| value | (u128::from(self.next()) << shift))
    }
}

fn advance_key(words: &mut [u32; WORDS], at: usize) -> usize {
    if at + 1 == WORDS {
        words[0] = words[WORDS - 1];
        1
    } else {
        at + 1
    }
}
